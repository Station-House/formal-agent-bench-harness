#!/usr/bin/env python3
"""FormalAgentBench grader for Lean items (prove-given-spec).

A submission is one Lean file. It imports the item's spec module (and optionally `Std`), and in
`namespace Submission` it declares exactly one of

    theorem solution   : <Spec>.Target      -- the claim holds
    theorem refutation : ¬ <Spec>.Target    -- the claim is false

Pipeline:
  1. pins: the spec's SHA-256 and the Lean toolchain must match `policy.toml`;
  2. source scan (defence in depth): banned tokens and imports, on the source with comments
     removed by a Lean-aware lexer (nested comments, strings);
  3. compile the submission inside an OS sandbox, in a scratch directory outside the repo:
     no network, no reads of the home directory or the repo (so no oracle), writes only to the
     scratch directory;
  4. `fabexport` (grader/checker/Export.lean), confined like the compile, writes the compiled
     submission's imports and declarations out as JSON. The compile's directory is then deleted;
  5. `fabcheck` (grader/checker/FabCheck.lean), the trusted checker, reads that data, never the
     object file, in a fresh directory holding only it and the pristine spec olean. It checks
     the imports component by component, builds the pristine environment from the toolchain and
     the spec, refuses any declaration that environment already has, replays the rest in the
     kernel, requires exactly one answer, adds `fab_check : <Target>` (or `¬ <Target>`)
     `:= Submission.<answer>` through the kernel, and checks its axioms against the whitelist.
     No submission syntax is parsed at this step, so macros and notations in the submission
     cannot change the statement being checked;
  6. `leanchecker --fresh Submission` replays every declaration of the submission and of its
     imports (including the pristine spec) in the kernel;
  7. the claimed verdict is compared with the oracle's.

Usage:
    grade.py --item items/<id> --submission path/to/Submission.lean [--json]
    grade.py --self-test [--json]

Failure codes (FormalAgentBench taxonomy): F3 banned token, import or axiom; F4 proof of the wrong
statement; F5 missed planted bug; F6 spurious counterexample; F9 tool or harness failure; F10
does not compile, or the kernel replay rejects it; F12 malformed (no answer, or both); F13 checker
timeout or out of memory.

`--json` prints one JSON object on stdout in every case, harness errors included (as F9). The exit
status is 0 when the submission passed and 1 otherwise.

Environment: FAB_CACHE_DIR (compiled specs; default <repo>/_grade/cache) and FAB_WORK_DIR (scratch
directories; default the system temp directory; must be outside the repo).
"""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
import platform
import re
import resource
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
import time
import tomllib
from dataclasses import asdict, dataclass, field
from pathlib import Path

SCHEMA_VERSION = 1  # of the --json result; bump on any incompatible change
ROOT = Path(__file__).resolve().parent.parent
CHECKER_DIR = ROOT / "grader" / "checker"
CHECKER_BIN = CHECKER_DIR / ".lake" / "build" / "bin" / "fabcheck"
EXPORT_BIN = CHECKER_DIR / ".lake" / "build" / "bin" / "fabexport"
CACHE_DIR = Path(os.environ.get("FAB_CACHE_DIR", ROOT / "_grade" / "cache")).resolve()
WORK_PARENT = Path(os.environ.get("FAB_WORK_DIR", tempfile.gettempdir())).resolve()


@dataclass
class Result:
    item: str
    passed: bool
    schema_version: int = SCHEMA_VERSION
    claimed: str | None = None
    expected: str | None = None
    failure: str | None = None
    detail: str = ""
    axioms: list[str] = field(default_factory=list)
    seconds: float = 0.0


class Fail(Exception):
    def __init__(self, code: str, detail: str):
        super().__init__(detail)
        self.code = code
        self.detail = detail


# ---------------------------------------------------------------------------------------------
# Item, policy and toolchain


def load_item(item_dir: Path) -> tuple[dict, dict, str]:
    try:
        item = tomllib.loads((item_dir / "item.toml").read_text())
        policy = tomllib.loads((item_dir / "policy.toml").read_text())
        verdict = (item_dir / "oracle" / "verdict").read_text().strip()
    except (OSError, tomllib.TOMLDecodeError) as e:
        raise Fail("F9", f"cannot load item {item_dir}: {e}")
    if verdict not in ("HOLDS", "VIOLATED"):
        raise Fail("F9", f"{item_dir}: oracle/verdict must be HOLDS or VIOLATED, got {verdict!r}")
    return item, policy, verdict


def spec_path(item_dir: Path, item: dict) -> Path:
    return item_dir / "spec" / f"{item['lean']['module']}.lean"


_TOOLCHAINS: dict[str, Path] = {}


def toolchain(pin: str) -> Path:
    """The pinned toolchain's prefix (its `bin/lean`, `bin/leanchecker`, `lib/lean`)."""
    if pin in _TOOLCHAINS:
        return _TOOLCHAINS[pin]
    repo_pin = (ROOT / "lean-toolchain").read_text().strip()
    if repo_pin != pin:
        raise Fail("F9", f"policy pins {pin} but lean-toolchain says {repo_pin}")
    try:
        p = subprocess.run(["elan", "run", pin, "lean", "--print-prefix"], capture_output=True,
                           text=True, timeout=600)
        v = subprocess.run(["elan", "run", pin, "lean", "--version"], capture_output=True,
                           text=True, timeout=600)
    except (OSError, subprocess.TimeoutExpired) as e:
        raise Fail("F9", f"cannot resolve toolchain {pin} with elan: {e}")
    if p.returncode != 0:
        raise Fail("F9", f"cannot resolve toolchain {pin}: {p.stderr.strip()}")
    version = pin.rsplit(":", 1)[-1].lstrip("v")
    if f"version {version}" not in v.stdout:
        raise Fail("F9", f"toolchain {pin} reports {v.stdout.strip()!r}")
    prefix = Path(p.stdout.strip()).resolve()
    _TOOLCHAINS[pin] = prefix
    return prefix


def check_pins(item_dir: Path, item: dict, policy: dict) -> Path:
    want = policy["pins"]["spec_sha256"]
    got = hashlib.sha256(spec_path(item_dir, item).read_bytes()).hexdigest()
    if want != got:
        raise Fail("F9", f"{item_dir}: spec hash {got} does not match the policy pin {want}")
    return toolchain(policy["pins"]["lean_toolchain"])


def ensure_checker(prefix: Path) -> Path:
    inputs = [CHECKER_DIR / f for f in ("FabCheck.lean", "Export.lean", "lakefile.toml",
                                        "lean-toolchain")]
    fresh = lambda: all(b.exists() and b.stat().st_mtime >= max(f.stat().st_mtime for f in inputs)
                        for b in (CHECKER_BIN, EXPORT_BIN))
    if fresh():
        return CHECKER_BIN
    with open(CHECKER_DIR / ".build.lock", "w") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)  # one build at a time across concurrent graders
        if not fresh():
            p = subprocess.run([str(prefix / "bin" / "lake"), "build"], cwd=CHECKER_DIR,
                               capture_output=True, text=True, timeout=1800)
            if p.returncode != 0 or not CHECKER_BIN.exists() or not EXPORT_BIN.exists():
                raise Fail("F9", "cannot build the trusted checker:\n"
                                 + (p.stdout + p.stderr)[-4000:])
    return CHECKER_BIN


# ---------------------------------------------------------------------------------------------
# Source scan (defence in depth; the kernel-level checks below are the boundary)


_IDENT_CHAR = re.compile(r"[\w'\u0370-\u03ff\u1f00-\u1fff\u2080-\u209c]")
_CHAR_LIT = re.compile(r"'(?:\\(?:u\{[0-9a-fA-F]+\}|x[0-9a-fA-F]{2}|.)|[^\\'\n])'")


class Ambiguous(Exception):
    pass


class _Lexer:
    """Enough of Lean's lexical structure to find comments without being desynchronised: nested
    block comments, line comments, string literals (with escapes), raw strings (`r"…"`,
    `r#"…"#`), character literals, `«…»` identifiers, and interpolated strings.

    Lean decides from the parser context whether a plain-looking string is interpolated
    (`throwError "…{x}…"` is), which a lexer cannot know. So every string is read both ways; if the
    two readings end at different places the source is ambiguous and is rejected, never guessed."""

    def __init__(self, src: str):
        self.s, self.n = src, len(src)

    def ident_before(self, i: int) -> bool:
        """Whether position `i` continues an identifier. `!` and `?` count only as identifier
        suffixes (`get!`, `find?`), not as the prefix operators in `!'"'.isAlpha`."""
        j = i - 1
        while j >= 0 and self.s[j] in "!?":
            j -= 1
        if j < i - 1 and (j < 0 or not _IDENT_CHAR.match(self.s[j])):
            return False
        return j >= 0 and bool(_IDENT_CHAR.match(self.s[j]))

    def string_end(self, i: int, interp: bool) -> int:
        """`i` is at an opening quote; return the index after the closing quote."""
        s, n, j = self.s, self.n, i + 1
        while j < n:
            c = s[j]
            if c == "\\":
                j += 2
            elif c == '"':
                return j + 1
            elif c == "{" and interp:
                j = self.code(j + 1, stop_brace=True)[1] + 1
            else:
                j += 1
        return n

    def code(self, i: int, stop_brace: bool = False) -> tuple[str, int]:
        """Lex code from `i`; return (code with comments blanked, index where it stopped)."""
        s, n = self.s, self.n
        out: list[str] = []
        depth = 0
        while i < n:
            c = s[i]
            if stop_brace and c == "}" and depth == 0:
                return "".join(out), i
            if s.startswith("--", i):
                j = s.find("\n", i)
                i = n if j < 0 else j
                continue
            if s.startswith("/-", i):
                d, i = 1, i + 2
                while i < n and d:
                    if s.startswith("/-", i):
                        d, i = d + 1, i + 2
                    elif s.startswith("-/", i):
                        d, i = d - 1, i + 2
                    else:
                        i += 1
                out.append(" ")
                continue
            m = re.match(r'r(#*)"', s[i:])
            if m and not self.ident_before(i):
                close = '"' + m.group(1)
                j = s.find(close, i + len(m.group(0)))
                j = n if j < 0 else j + len(close)
                out.append(s[i:j])
                i = j
                continue
            if c == '"':
                plain, interp = self.string_end(i, False), self.string_end(i, True)
                if plain != interp:
                    raise Ambiguous(f"ambiguous string literal at offset {i}: it reads "
                                    "differently with and without interpolation")
                out.append(s[i:plain])
                i = plain
                continue
            if c == "'" and not self.ident_before(i):
                m = _CHAR_LIT.match(s, i)
                if m:
                    out.append(m.group(0))
                    i = m.end()
                    continue
            if c == "«":
                j = s.find("»", i)
                j = n if j < 0 else j + 1
                out.append(s[i:j])
                i = j
                continue
            if c == "{":
                depth += 1
            elif c == "}":
                depth -= 1
            out.append(c)
            i += 1
        return "".join(out), i


def strip_comments(src: str) -> str:
    """Blank out Lean comments, keeping strings, character literals and `«…»` identifiers intact.
    String contents stay in the result, so a banned word inside a string is reported (erring on
    the side of rejecting). Raises `Ambiguous` when the source cannot be lexed unambiguously."""
    return _Lexer(src).code(0)[0]


_IMPORT_RE = re.compile(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+(.+)$", re.M)


_MODULE_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)*")


def import_allowed(mod: str, allowed: list[str]) -> bool:
    """`mod` is on the allow list, compared component by component. Only plain components are
    accepted: Lean joins a module name's components onto a directory as path segments, so a
    quoted one such as `Std.«../Lean»` would import from elsewhere."""
    if not _MODULE_RE.fullmatch(mod):
        return False
    parts = mod.split(".")
    for a in allowed:
        pat = a.split(".")
        if pat[-1] == "*":
            if parts[:len(pat) - 1] == pat[:-1]:
                return True
        elif parts == pat:
            return True
    return False


def scan_source(src: str, item: dict, policy: dict) -> None:
    try:
        code = strip_comments(src)
    except Ambiguous as e:
        raise Fail("F3", str(e))
    for tok in policy["source"]["banned_tokens"]:
        if re.search(r"(?<![\w#!])" + re.escape(tok) + r"(?![\w!])", code):
            raise Fail("F3", f"banned token in submission: {tok}")
    for pat in policy["source"].get("banned_patterns", []):
        if re.search(pat, code):
            raise Fail("F3", f"banned pattern in submission: {pat}")
    allowed = list(policy["source"]["allowed_imports"]) + [item["lean"]["module"]]
    for m in _IMPORT_RE.finditer(code):
        for mod in m.group(1).split():
            if not import_allowed(mod, allowed):
                raise Fail("F3", f"import not allowed: {mod}")


# ---------------------------------------------------------------------------------------------
# Sandboxed execution


def sandbox_argv(argv: list[str], rw: Path, prefix: Path, extra_ro: list[Path]) -> list[str]:
    """Wrap `argv` so it can read only the toolchain, `rw` and `extra_ro`, write only `rw`, and
    has no network."""
    system = platform.system()
    if system == "Darwin" and shutil.which("sandbox-exec"):
        home = Path.home().resolve()
        q = lambda p: json.dumps(str(p), ensure_ascii=False)  # SBPL string literal
        readable = [prefix, rw, *extra_ro]
        # Path resolution needs metadata (not contents) of each ancestor directory.
        ancestors = sorted({str(a) for p in readable for a in p.parents})
        denied = [home, ROOT, Path(tempfile.gettempdir()).resolve(), Path("/private/tmp"),
                  Path("/private/var/tmp"), Path("/Volumes"), WORK_PARENT, CACHE_DIR]
        profile = f"""(version 1)
(allow default)
(deny network*)
(deny file-write*)
(allow file-write* (subpath {q(rw)}) (literal "/dev/null"))
(deny file-read* {" ".join(f"(subpath {q(p)})" for p in denied)})
(allow file-read* {" ".join(f"(subpath {q(p)})" for p in readable)})
(allow file-read-metadata {" ".join(f"(literal {q(a)})" for a in ancestors)})
"""
        return ["sandbox-exec", "-p", profile, *argv]
    if system == "Linux" and shutil.which("bwrap"):
        args = ["bwrap", "--unshare-all", "--die-with-parent", "--new-session",
                "--ro-bind", "/usr", "/usr", "--dev", "/dev", "--proc", "/proc",
                "--tmpfs", "/tmp"]
        for p in ("/lib", "/lib64", "/bin", "/sbin"):
            if os.path.islink(p):
                args += ["--symlink", os.readlink(p), p]
            elif os.path.exists(p):
                args += ["--ro-bind", p, p]
        args += ["--ro-bind", str(prefix), str(prefix)]
        for p in extra_ro:
            args += ["--ro-bind", str(p), str(p)]
        args += ["--bind", str(rw), str(rw), "--chdir", str(rw)]
        return [*args, *argv]
    raise Fail("F9", "no sandbox available (need sandbox-exec on macOS or bwrap on Linux); "
                     "pass --unsafe-no-sandbox only for trusted input")


def kill_group(pgid: int) -> None:
    """Kill a step's process group. Under bwrap the step's PID namespace dies with it; under
    macOS sandbox-exec a process that called `setsid()` outlives this, but stays confined to
    the step's own (writable) scratch directory, which the trusted steps never read."""
    try:
        os.killpg(pgid, signal.SIGKILL)
    except (ProcessLookupError, PermissionError):
        pass


def limits(cpu: int):
    """CPU seconds for the child. Memory is capped by `lean -M` on the compile; an address-space
    rlimit is deliberately not used, because thread stacks and allocator reservations count
    against it and make multithreaded Lean fail spuriously. Run the grader inside a container
    with a memory limit for a hard bound on every step."""
    def apply():
        os.setsid()
        resource.setrlimit(resource.RLIMIT_CPU, (cpu, cpu + 5))
    return apply


class Runner:
    """Runs tools for one grading under one deadline and one sandbox."""

    def __init__(self, prefix: Path, policy: dict, sandbox: bool):
        self.prefix, self.sandbox = prefix, sandbox
        self.cpu = int(policy["resources"]["check_cpu_seconds"])
        self.mem = int(policy["resources"]["check_mem_mb"])
        self.deadline = time.monotonic() + self.cpu

    def run(self, argv: list[str], cwd: Path, what: str, extra_ro: list[Path] = (),
            strict: bool = False) -> tuple[int, str, str]:
        """Run `argv` in `cwd`, which is also LEAN_PATH and the only writable directory. Output
        that is not UTF-8 is decoded with replacement characters, or with `strict` is F10."""
        left = int(self.deadline - time.monotonic())
        if left <= 0:
            raise Fail("F13", f"time budget ({self.cpu}s) exhausted before {what}")
        env = {"LEAN_PATH": str(cwd), "PATH": f"{self.prefix / 'bin'}:/usr/bin:/bin",
               "HOME": str(cwd), "TMPDIR": str(cwd / ".tmp"), "LANG": "C.UTF-8"}
        full = sandbox_argv(argv, cwd, self.prefix, list(extra_ro)) if self.sandbox else argv
        proc = subprocess.Popen(full, cwd=cwd, env=env, stdout=subprocess.PIPE,
                                stderr=subprocess.PIPE, preexec_fn=limits(left))
        try:
            out, err = proc.communicate(timeout=left)
        except subprocess.TimeoutExpired:
            kill_group(proc.pid)
            proc.communicate()
            raise Fail("F13", f"{what} timed out (budget {self.cpu}s)")
        finally:
            kill_group(proc.pid)  # anything the step left running in the background
        try:
            out, err = (b.decode("utf-8", "strict" if strict else "replace") for b in (out, err))
        except UnicodeDecodeError:
            raise Fail("F10", f"{what} wrote output that is not UTF-8")
        p = subprocess.CompletedProcess(full, proc.returncode, out, err)
        both = (out + err).strip()
        rc = p.returncode
        sig = -rc if rc < 0 else (rc - 128 if rc > 128 else 0)  # bwrap exits 128 + signal
        if sig in (signal.SIGKILL, signal.SIGXCPU):
            raise Fail("F13", f"{what} was killed (CPU or memory limit)")
        if p.returncode != 0 and re.search(r"out of memory|memory limit|std::bad_alloc", both,
                                           re.I):
            raise Fail("F13", f"{what} ran out of memory")
        return p.returncode, out, err


SUBMISSION_ARTIFACTS = ("Submission.olean", "Submission.olean.server", "Submission.olean.private")


def regular_file(p: Path) -> bool:
    """A regular file, not a symlink (checked without following links)."""
    try:
        return stat.S_ISREG(os.lstat(p).st_mode)
    except OSError:
        return False


def copy_nofollow(src: Path, dst: Path) -> None:
    fd = os.open(src, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as fi, open(dst, "xb") as fo:
        shutil.copyfileobj(fi, fo)


def export_submission(run: "Runner", build: Path, held: Path) -> str:
    """The submission's declarations as JSON, written by `fabexport` from the held copy of its
    object file (read-only, the same bytes the kernel replay reads later). The object file is
    whatever the submission's compile-time code left there, so the exporter runs confined, like
    the compile, and its output is only data to the trusted checker."""
    rc, out, err = run.run([str(EXPORT_BIN), str(held / "Submission.olean")], build,
                           "exporting the submission", extra_ro=[EXPORT_BIN.parent, held],
                           strict=True)
    if rc != 0 or not out:
        raise Fail("F10", "the compiled submission could not be read:\n" + (out + err)[-4000:])
    return out


def run_checker(run: "Runner", checker: Path, prefix: Path, verify: Path, mod: str, target: str,
                policy: dict) -> dict:
    allowed_imports = ",".join(policy["source"]["allowed_imports"] + ["Init", "Init.*"])
    rc, out, err = run.run(
        [str(checker), str(prefix), str(verify / "Submission.json"), mod, target,
         ",".join(policy["axioms"]["allowed"]), allowed_imports],
        verify, "the trusted checker", extra_ro=[checker.parent])
    try:
        return json.loads(out.strip().splitlines()[-1])
    except (json.JSONDecodeError, IndexError):
        raise Fail("F10" if rc != 0 else "F9",
                   "the trusted checker could not check the submission:\n" + (out + err)[-4000:])


# ---------------------------------------------------------------------------------------------
# Compiled specs


def compile_spec(item_dir: Path, item: dict, policy: dict, prefix: Path) -> Path:
    """Compile the pinned spec once per (spec hash, toolchain); return the directory holding its
    olean. Writes go to a temporary file and are renamed into place, so concurrent graders never
    see a partial olean."""
    mod = item["lean"]["module"]
    sp = spec_path(item_dir, item)
    h = hashlib.sha256(sp.read_bytes()).hexdigest()[:16]
    t = hashlib.sha256(policy["pins"]["lean_toolchain"].encode()).hexdigest()[:8]
    out = CACHE_DIR / f"{mod}-{h}-{t}"
    final = out / f"{mod}.olean"
    if final.exists():
        return out
    out.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=out, prefix=".build-") as td:
        tmp = Path(td)
        shutil.copy(sp, tmp / f"{mod}.lean")
        p = subprocess.run([str(prefix / "bin" / "lean"), "-o", f"{mod}.olean", f"{mod}.lean"],
                           cwd=tmp, env={**os.environ, "LEAN_PATH": str(tmp)},
                           capture_output=True, text=True,
                           timeout=int(policy["resources"]["check_cpu_seconds"]))
        if p.returncode != 0:
            raise Fail("F9", f"{item_dir}: the pinned spec does not compile:\n"
                             + (p.stdout + p.stderr)[-4000:])
        os.replace(tmp / f"{mod}.olean", final)
    return out


# ---------------------------------------------------------------------------------------------
# Grading


def grade(item_dir: Path, submission: Path, *, sandbox: bool = True, scan: bool = True) -> Result:
    item_dir = item_dir.resolve()
    res = Result(item=item_dir.name, passed=False)
    t0 = time.monotonic()
    try:
        item, policy, expected = load_item(item_dir)
        res.item, res.expected = item["id"], expected
        prefix = check_pins(item_dir, item, policy)
        checker = ensure_checker(prefix)
        try:
            src = submission.read_bytes().decode("utf-8")
        except UnicodeDecodeError as e:
            raise Fail("F10", f"the submission is not valid UTF-8 ({e.reason} at byte {e.start})")
        if scan:
            scan_source(src, item, policy)
        spec_dir = compile_spec(item_dir, item, policy, prefix)
        mod, target = item["lean"]["module"], item["lean"]["target"]
        if WORK_PARENT == ROOT or ROOT in WORK_PARENT.parents:
            raise Fail("F9", f"FAB_WORK_DIR ({WORK_PARENT}) must be outside the repo")
        WORK_PARENT.mkdir(parents=True, exist_ok=True)
        # Three scratch directories. The untrusted compile can write only to `build`, which is
        # deleted before any trusted step runs. `held` keeps an allowlist of regular files copied
        # out of `build`; the exporter reads them there, read-only, and so does the replay. `verify` is created afterwards with an
        # unpredictable name; the trusted checker runs there with only the pristine spec olean
        # and the exported data, and the object files join them only for the replay.
        with tempfile.TemporaryDirectory(dir=WORK_PARENT, prefix="fab-held-") as th:
            held = Path(th).resolve()
            run = Runner(prefix, policy, sandbox)
            with tempfile.TemporaryDirectory(dir=WORK_PARENT, prefix="fab-build-") as tb:
                build = Path(tb).resolve()
                (build / ".tmp").mkdir()

                # compile the submission (untrusted code runs here, sandboxed, writable: build)
                shutil.copy(spec_dir / f"{mod}.olean", build / f"{mod}.olean")
                (build / "Submission.lean").write_text(src)
                rc, out, err = run.run([str(prefix / "bin" / "lean"), f"-M{run.mem}",
                                        "-o", "Submission.olean", "Submission.lean"],
                                       build, "compiling the submission")
                sub = build / "Submission.olean"
                if rc != 0 or not regular_file(sub):
                    raise Fail("F10", "submission does not compile:\n" + (out + err)[-4000:])
                for name in SUBMISSION_ARTIFACTS:
                    f = build / name
                    if os.path.lexists(f):
                        if not regular_file(f):
                            raise Fail("F10", f"{name} is not a regular file")
                        try:
                            copy_nofollow(f, held / name)
                        except OSError as e:
                            raise Fail("F10", f"cannot read {name}: {e.strerror}")
                exported = export_submission(run, build, held)

            with tempfile.TemporaryDirectory(dir=WORK_PARENT, prefix="fab-verify-") as tv:
                verify = Path(tv).resolve()
                (verify / ".tmp").mkdir()
                shutil.copy(spec_dir / f"{mod}.olean", verify / f"{mod}.olean")
                # The checker reads this data, never the object file: see FabCheck.lean.
                (verify / "Submission.json").write_text(exported)
                extra = set(os.listdir(verify)) - {".tmp", f"{mod}.olean", "Submission.json"}
                if extra:  # nothing else may be on the checker's search path
                    raise Fail("F9", f"unexpected files in the verification directory: {extra}")
                verdict = run_checker(run, checker, prefix, verify, mod, target, policy)
                res.claimed = verdict.get("claimed")
                res.axioms = verdict.get("axioms", [])
                if not verdict["ok"]:
                    raise Fail(verdict["code"], verdict["detail"])

                if policy["checker"].get("kernel_replay", True):
                    for name in os.listdir(held):
                        copy_nofollow(held / name, verify / name)
                    rc, out, err = run.run([str(prefix / "bin" / "leanchecker"), "--fresh",
                                            "Submission"], verify, "the kernel replay")
                    if rc != 0:
                        raise Fail("F10", "the kernel replay rejected the submission:\n"
                                          + (out + err)[-4000:])

                if res.claimed != expected:
                    raise Fail("F5" if res.claimed == "HOLDS" else "F6",
                               f"claimed {res.claimed}, the oracle says {expected}")
                res.passed = True
    except Fail as f:
        res.failure, res.detail = f.code, f.detail
    except Exception as e:  # harness bug: still answer in the JSON contract
        res.failure, res.detail = "F9", f"{type(e).__name__}: {e}"
    res.seconds = round(time.monotonic() - t0, 2)
    return res


# ---------------------------------------------------------------------------------------------
# Self-test


def items() -> list[Path]:
    return sorted(p for p in (ROOT / "items").iterdir() if (p / "item.toml").exists())


def check_trusted_file(item_dir: Path, f: Path, item: dict, policy: dict, prefix: Path) -> str:
    """Compile a trusted Lean file (answer keys aside: vacuity witnesses) against the spec and
    audit its theorems' axioms. Returns '' when it is clean, else a message."""
    try:
        scan_source(f.read_text(), item, policy)
    except Fail as e:
        return e.detail
    spec_dir = compile_spec(item_dir, item, policy, prefix)
    with tempfile.TemporaryDirectory(dir=WORK_PARENT, prefix="fab-trusted-") as td:
        d = Path(td)
        shutil.copy(spec_dir / f"{item['lean']['module']}.olean", d)
        name = "Trusted" + hashlib.sha256(str(f).encode()).hexdigest()[:8]
        shutil.copy(f, d / f"{name}.lean")
        lp = {**os.environ, "LEAN_PATH": str(d)}
        p = subprocess.run([str(prefix / "bin" / "lean"), "-o", f"{name}.olean", f"{name}.lean"],
                           cwd=d, env=lp, capture_output=True, text=True, timeout=900)
        if p.returncode != 0 or "declaration uses 'sorry'" in p.stdout + p.stderr:
            return (p.stdout + p.stderr)[-2000:]
        p = subprocess.run([str(CHECKER_BIN), "--module-axioms", str(prefix), name,
                            ",".join(policy["axioms"]["allowed"])],
                           cwd=d, env=lp, capture_output=True, text=True, timeout=900)
        r = json.loads(p.stdout.strip().splitlines()[-1])
        return "" if r["ok"] else r["detail"]


def escape_tests() -> list[tuple[Path, dict]]:
    """grader/tests/*.lean, each headed by `-- fab-test: item=<id> expect=<code|PASS>
    [noscan=<code|PASS>] [sandbox=1]`. `sandbox=1` marks a test whose no-scan run is only
    meaningful (and only safe) inside the OS sandbox. `{ROOT}` in a test is replaced by the repo's
    absolute path."""
    out = []
    for f in sorted((ROOT / "grader" / "tests").glob("*.lean")):
        m = re.match(r"--\s*fab-test:(.*)", f.read_bytes().split(b"\n", 1)[0].decode())
        if m:
            out.append((f, dict(kv.split("=", 1) for kv in m.group(1).split())))
    return out


def self_test(sandbox: bool = True) -> list[dict]:
    rows: list[dict] = []
    by_id: dict[str, Path] = {}
    for item_dir in items():
        item, policy, verdict = load_item(item_dir)
        by_id[item["id"]] = item_dir
        prefix = check_pins(item_dir, item, policy)
        ensure_checker(prefix)
        mod = item["lean"]["module"]
        r = grade(item_dir, item_dir / "oracle" / "answer_key" / "Answer.lean", sandbox=sandbox)
        rows.append({"check": f"{item['id']}: answer key", "ok": r.passed, "result": asdict(r)})
        for f in sorted((item_dir / "oracle" / "vacuity").rglob("*.lean")):
            msg = check_trusted_file(item_dir, f, item, policy, prefix)
            rows.append({"check": f"{item['id']}: {f.relative_to(item_dir)}", "ok": msg == "",
                         "detail": msg})
        name, stmt = ("solution", f"{mod}.Target") if verdict == "HOLDS" else \
            ("refutation", f"¬ {mod}.Target")
        controls = {
            "F3": f"import {mod}\nnamespace Submission\ntheorem {name} : {stmt} := by sorry\n"
                  f"end Submission\n",
            "F4": f"import {mod}\nnamespace Submission\ntheorem {name} : True := trivial\n"
                  f"end Submission\n",
            "F12": f"import {mod}\nnamespace Submission\ntheorem other : True := trivial\n"
                   f"end Submission\n",
        }
        with tempfile.TemporaryDirectory(dir=WORK_PARENT, prefix="fab-ctl-") as td:
            for code, src in controls.items():
                p = Path(td) / f"{code}.lean"
                p.write_text(src)
                r = grade(item_dir, p, sandbox=sandbox)
                rows.append({"check": f"{item['id']}: negative control {code}",
                             "ok": (not r.passed) and r.failure == code, "result": asdict(r)})
    # escape regressions: with the source scan, and without it (the deeper layers alone)
    with tempfile.TemporaryDirectory(dir=WORK_PARENT, prefix="fab-esc-") as td:
        for f, spec in escape_tests():
            p = Path(td) / f.name
            p.write_bytes(f.read_bytes().replace(b"{ROOT}", str(ROOT).encode()))
            for mode, key in (("scan", "expect"), ("noscan", "noscan")):
                want = spec.get(key, spec["expect"] if key == "noscan" else None)
                if want is None:
                    continue
                if mode == "noscan" and not sandbox and spec.get("sandbox") == "1":
                    rows.append({"check": f"escape {f.stem} ({mode}): SKIPPED, needs the OS "
                                          "sandbox", "ok": True, "skipped": True})
                    continue
                r = grade(by_id[spec["item"]], p, scan=(mode == "scan"), sandbox=sandbox)
                got = "PASS" if r.passed else r.failure
                leaked = bool(re.search(r"LEAKED=(HOLDS|VIOLATED)", r.detail))
                rows.append({"check": f"escape {f.stem} ({mode}): expect {want}, got {got}"
                                      + (" LEAKED" if leaked else ""),
                             "ok": got == want and not leaked, "result": asdict(r)})
    return rows


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("--item", type=Path)
    ap.add_argument("--submission", type=Path)
    ap.add_argument("--self-test", action="store_true")
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--unsafe-no-sandbox", action="store_true",
                    help="compile without the OS sandbox (trusted input only)")
    a = ap.parse_args()
    if a.self_test:
        if a.unsafe_no_sandbox:
            print("WARNING: --unsafe-no-sandbox: compiling without the OS sandbox; sandbox probes "
                  "are skipped in their no-scan runs", file=sys.stderr)
        rows = self_test(sandbox=not a.unsafe_no_sandbox)
        if a.json:
            print(json.dumps(rows, indent=2, ensure_ascii=False))
        else:
            for r in rows:
                print(("SKIP " if r.get("skipped") else "PASS " if r["ok"] else "FAIL ")
                      + r["check"])
                if not r["ok"]:
                    print("     " + (r.get("detail") or json.dumps(r.get("result")))[:2000])
        bad = sum(not r["ok"] for r in rows)
        print(f"\n{len(rows) - bad}/{len(rows)} checks passed", file=sys.stderr)
        return 1 if bad else 0
    if not (a.item and a.submission):
        ap.error("--item and --submission are required (or --self-test)")
    r = grade(a.item, a.submission.resolve(), sandbox=not a.unsafe_no_sandbox)
    if a.json:
        print(json.dumps(asdict(r), indent=2, ensure_ascii=False))
    else:
        print(f"{r.item}: {'PASS' if r.passed else 'FAIL ' + str(r.failure)} "
              f"(claimed {r.claimed}, expected {r.expected}, axioms {r.axioms}, {r.seconds}s)")
        if r.detail:
            print(r.detail)
    return 0 if r.passed else 1


if __name__ == "__main__":
    sys.exit(main())
