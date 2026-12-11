# FormalAgentBench

FormalAgentBench measures how well DI models and agents do formal verification. Each item
describes a system and pins a formal claim about it. The task is to **prove the claim or refute
it**, and a machine checker grades the answer. Some items are planted bugs: the claim is false, and
the only passing answer is a checked refutation.

This repository is FormalAgentBench's public part: the grader, its trusted checker and escape
tests, and the public items with their answer keys and vacuity witnesses. The first items are
Lean 4 (core library only); Quint and TLA+ items follow. Held-out items are not in this repository.

The public items are a public split: treat them as contaminated for any model that may have seen
this repository. Every item file carries a canary GUID (in `item.toml`), so training corpora can
filter them out and contamination can be tested.

## Items

| id | title | domain | difficulty | verdict |
|---|---|---|---|---|
| [fab-0001](items/fab-0001-quorum-accountability) | Quorum accountability for a witnessed log | consensus and protocols | easy | HOLDS |
| [fab-0002](items/fab-0002-beacon-seed) | A seed fixed before the beacon | cryptographic schemes | medium | HOLDS |
| [fab-0003](items/fab-0003-pro-rata-payout) | An exact pro-rata payout | smart contracts | medium | HOLDS |
| [fab-0004](items/fab-0004-fixed-point-error-bound) | An error budget for a fixed-point weighted score | ML infrastructure | easy | VIOLATED |

The verdict column is the oracle's answer, so it gives the task away. An agent under evaluation
should see only an item's `system.md`, `properties.md` and `spec/`, never `oracle/` or this table.

## Repository layout

```
items/             the items (below)
grader/grade.py    the grader (Python orchestration)
grader/checker/    the trusted checker and the exporter (Lean; the checker reads data only)
grader/tests/      escape regression tests
```

## Item layout

```
items/<id>-<slug>/
  item.toml        id, track, split, domain, languages, difficulty, planted_bug, source, Lean module
  system.md        the system, in prose
  properties.md    what "verified" means, in prose
  spec/<Mod>.lean  the pinned statement: definitions and `<Mod>.Target : Prop`
  policy.toml      spec hash, toolchain, axiom whitelist, banned tokens, allowed imports, resource caps
  oracle/
    verdict        HOLDS | VIOLATED
    answer_key/    a reference submission (expert-checked), graded like any other
    witness/       for VIOLATED items: the counterexample, explained
    vacuity/
      property/    the claim rejects what it should: hypotheses are needed, bounds are tight,
                   plausible wrong implementations (mutants) fail it
      model/       the definitions reach meaningful states: the hypotheses can hold together
```

Vacuity witnesses are an acceptance gate for the item, not part of grading. They make sure that a
claim is not trivially true or trivially false, and that the model is not over-constrained.

## Submissions

A submission is one Lean file. It imports the item's spec module (and optionally `Std`), and in
`namespace Submission` it declares exactly one of:

```lean
theorem solution   : FAB0001.Target := ...   -- the claim holds
theorem refutation : ¬ FAB0001.Target := ... -- the claim is false
```

Helper definitions and lemmas are allowed anywhere in the file.

## Grading

```
python3 grader/grade.py --item items/fab-0001-quorum-accountability --submission my.lean [--json]
python3 grader/grade.py --self-test
```

Requirements: [elan](https://github.com/leanprover/elan) (the grader uses the toolchain pinned in
`lean-toolchain` and `policy.toml`, and builds its trusted checker with it on first use), Python
3.11 or later, and an OS sandbox: `sandbox-exec` on macOS or `bwrap` (bubblewrap) on Linux.

The pipeline:

1. **Pins.** The spec must match the SHA-256 in `policy.toml`, and the toolchain must match the
   pinned version.
2. **Source scan (defence in depth).** Banned tokens (`sorry`, `native_decide`, `axiom`,
   `#eval`, `elab`, …) and imports outside the whitelist are rejected, after a Lean-aware lexer
   removes comments. The lexer handles nested comments, strings, raw strings, character literals
   and `«…»` identifiers. Lean decides from context whether a string is interpolated, so the
   lexer reads each string both ways and rejects the file if the readings disagree (for example
   `s!"{"/-"}"`, or a plain `"{"`). The checks below do not depend on this scan.
3. **Compile, sandboxed.** The submission is compiled against the pinned spec in its own scratch
   directory outside the repo. The sandbox allows no network, no reads (of contents or metadata)
   of the home directory, the repo, the temp directories or the cache (so the oracle is out of
   reach), and writes only to that scratch directory. One CPU budget (`check_cpu_seconds`) covers
   the whole grading; the compile's memory is capped by `lean -M` (`check_mem_mb`). For a hard
   memory bound on every step, run the grader in a container with a memory limit.
4. **Export, confined** (`grader/checker/Export.lean`, `fabexport`). The submission's object file
   is whatever its compile-time code left there, and Lean's loader trusts the names, hashes and
   flags in it. So it is never loaded by anything trusted. The submission's olean files are set
   aside as regular files (symlinks are refused), and the exporter reads that copy, read-only,
   inside the same sandbox as the compile and writes its declarations out as plain JSON, which is
   untrusted data. The compile's scratch directory is then deleted. A second scratch directory
   with an unpredictable name is created for verification, holding only the pristine spec olean
   and the JSON. Nothing the compile wrote can reach the checker's search path.
5. **Trusted checker** (`grader/checker/FabCheck.lean`, `fabcheck`). It reads that data only. It
   rebuilds every name, level and expression with ordinary constructors; checks the submission's
   imports component by component (the spec module must be among them, and a component such as `..`
   or a path is refused, since Lean resolves module names to file paths); imports the pristine
   environment (the spec and the allowed toolchain modules, each of which must resolve to a file of
   the toolchain or the spec olean); refuses any declaration whose name that environment already
   has, so nothing can stand in for `propext` or the spec's own constants; replays every declaration
   through the kernel on top of it; requires exactly one of `Submission.solution` and
   `Submission.refutation`; adds `fab_check : <Target>` (or `¬ <Target>`) `:= Submission.<answer>`
   through the kernel; and walks the axioms `fab_check` rests on: one the submission declares is
   never allowed, and any other must be on the whitelist (`propext`, `Classical.choice`,
   `Quot.sound`). No submission syntax is parsed at this step, so macros and notations in the
   submission cannot change the statement being checked, and the answer's type must be
   definitionally equal to the pinned statement. The exporter and the checker's decoder are adapted
   from the `lean_common` checker in PrimeIntellect-ai/prime-envs (Apache-2.0).
6. **Kernel replay.** `leanchecker --fresh Submission` re-checks every declaration of the
   compiled submission and of everything it imports, the pristine spec included. It is a second
   look at the compiled file, not the boundary: the checker's replay of rebuilt declarations is.
   The submission's olean files join the verification directory only now, after the checker.
7. **Verdict.** The claimed verdict is compared with the oracle's.

Failure codes (from the FormalAgentBench failure taxonomy):

| code | meaning |
|---|---|
| F3 | banned token, import or axiom |
| F4 | the answer does not prove the pinned statement |
| F5 | missed planted bug (claimed HOLDS on a VIOLATED item) |
| F6 | spurious counterexample (claimed VIOLATED on a HOLDS item) |
| F9 | tool or harness failure (including a missing sandbox) |
| F10 | does not compile, or the kernel replay rejects it |
| F12 | malformed: neither `solution` nor `refutation`, or both |
| F13 | time or memory budget exhausted |

With a sound kernel, a submission that passes step 5 has the oracle's verdict, so F5 and F6
should never occur in Lean. They are kept so that grading reads the same for languages where
verdicts come from model checkers.

### The JSON contract

`--json` prints exactly one JSON object on stdout, in every case (harness errors are reported as
F9):

```json
{"item": "fab-0004", "passed": true, "schema_version": 1, "claimed": "VIOLATED",
 "expected": "VIOLATED", "failure": null, "detail": "", "axioms": [], "seconds": 21.1}
```

The exit status is 0 if the submission passed and 1 otherwise. `schema_version` changes on any
incompatible change to this object. Any language can drive the grader through this contract.

### Self-test

`--self-test` checks the following:

- every answer key passes;
- every vacuity witness compiles, and its theorems use only whitelisted axioms;
- three negative controls per item fail with their codes: a `sorry` proof (F3), a proof of the
  wrong statement (F4), and no answer (F12);
- every escape test in `grader/tests/` fails with its expected code. Each test runs twice: once
  with the source scan, and once without it, so the deeper layers are tested on their own. No test
  may leak the oracle.

The escape tests include the probes from an independent review: macro hijacks of `Target`,
spoofed axiom reports, comment markers hidden in strings, meta imports and elaboration-time IO.
They also include sandbox probes that try to read the oracle, list the repo and write to the cache.
CI runs the self-test on every push.

## Using FormalAgentBench from an RL environment

The grader is the environment's verifier. For one episode on an item:

- **Observation:** `system.md`, `properties.md`, `spec/<Mod>.lean`, `policy.toml` (the toolchain,
  allowed imports, allowed axioms and banned tokens) and `lean-toolchain`. Leave out `oracle/`,
  `item.toml`'s `planted_bug` field, and this README's item table.
- **Tools:** whatever the harness under study provides, such as compiling a draft against the
  spec, reading goal states, or searching for lemmas. A draft compiles with the pinned `lean` and
  `LEAN_PATH` pointing at a directory that holds the compiled spec (`compile_spec` in `grade.py`
  builds it).
- **Action:** a final submission file.
- **Reward:** `grade.py --item <dir> --submission <file> --json`. `passed` is the binary reward.
  `failure` gives a failure-mode label for analysis, and it can shape a reward if you want one
  (for example F10 scored above F3).

The grader runs untrusted Lean, and elaboration can run code. Run the grader itself inside your
environment's isolation as well: the OS sandbox above protects the repo and the oracle, but it is
not a substitute for running untrusted workloads in a container or VM. `FAB_WORK_DIR` and
`FAB_CACHE_DIR` move the scratch and cache directories, for example off a read-only repo mount.

## Adding an item

1. Write `spec/<Mod>.lean` with Lean core only (no Mathlib). Give it a module docstring that
   states the task, and end it with `def Target : Prop`.
2. Write `system.md`, `properties.md`, `item.toml` and `policy.toml`. The policy pins the spec's
   SHA-256: `shasum -a 256 spec/<Mod>.lean`.
3. Write an answer key, `oracle/answer_key/Answer.lean`, in submission form.
4. Write vacuity witnesses: property-side (hypotheses needed, bounds tight, mutants rejected) and
   model-side (hypotheses jointly satisfiable in instances with content).
5. Run `python3 grader/grade.py --self-test`.

## Licence

- **Code and Lean** (`grader/`, the items' `.lean` and `.toml` files, CI): [Apache License
  2.0](LICENSE).
- **Prose** (this README, `CONTRIBUTING.md`, the items' `.md` files): [Creative Commons
  Attribution 4.0](LICENSE-docs).

Copyright 2026 Stationhouse. Contributions are signed off under the Developer Certificate of
Origin; see [CONTRIBUTING.md](CONTRIBUTING.md). Report grader escapes privately through GitHub's
security advisories.

## Not here yet

Quint and TLA+ items, and their model-checker grading (bounds and inductive invariants pinned in
`policy.toml`); held-out items with committed hashes and custody; budget tiers (tokens, wall
clock, tool calls); and specify-then-prove items, where the agent writes the spec and hidden
witnesses grade it.
