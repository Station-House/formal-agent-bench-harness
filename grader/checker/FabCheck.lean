import Lean

/-!
# fabcheck: the grader's trusted checker

    fabcheck <sysroot> <Submission.json> <specModule> <target> <allowedAxioms> <allowedImports>

`allowedAxioms` and `allowedImports` are comma-separated; an import entry ending in `.*` allows a
module prefix. The search path is `<sysroot>/lib/lean` plus `LEAN_PATH`, which the grader points
at its working directory, holding only the pristine spec olean and `Submission.json`.

The checker never loads the submission's object file. A submission runs code while it compiles
and can leave any bytes it likes where its object file belongs, and Lean's loader trusts the
names, hashes and flags it maps (GHSA-3738-q9xw-3328: an axiom of the submission's own, renamed
`propext` inside the file, passed an earlier version of this checker). Instead `fabexport`, run
confined, writes the submission's declarations out as data, and this program:
1. decodes that data, rebuilding every name, level and expression with ordinary constructors;
2. checks the submission's imports against the allow list and requires the spec module among them;
3. imports the spec module and the submission's other (allowed, toolchain) imports: the pristine
   environment. Import names are checked component by component, and each must resolve to a
   file in the toolchain or in the grader's directory, so no import can load a file the
   submission wrote;
4. refuses any declaration whose name the pristine environment already has, so a submission can't
   stand in for `propext` or any other constant it doesn't own;
5. replays every declaration through the kernel on top of the pristine environment;
6. requires exactly one of `Submission.solution` and `Submission.refutation`, and `<target>` to be
   a constant of the spec module;
7. adds `fab_check : <target>` (or `¬ <target>`) `:= Submission.<name>` through the kernel, so the
   declared constant's type must be definitionally equal to the pinned statement;
8. walks the axioms `fab_check` rests on in the kernel's environment: an axiom the submission
   declares is never allowed, and any other must be on the allow list (and is then the pristine
   environment's own, by step 4).

The data format, its decoder and the axiom walk are adapted from the `lean_common` checker in
PrimeIntellect-ai/prime-envs (packages/lean_common/image/checker/ProofData.lean, Apache-2.0), by
way of the FormalAgentBench RL environment. Kernel replay of the compiled file
(`leanchecker --fresh`) remains a separate step in the grader. It prints one JSON object:
`{"ok", "code", "claimed", "axioms", "detail"}`.
-/

open Lean

structure Out where
  ok : Bool
  code : Option String := none
  claimed : Option String := none
  axioms : Array String := #[]
  detail : String := ""
deriving ToJson

def emit (o : Out) : IO UInt32 := do
  IO.println (toJson o).compress
  return if o.ok then 0 else 1

/-- A component a toolchain module name can have: `[A-Za-z_][A-Za-z0-9_]*`. -/
def plainComponent (s : String) : Bool :=
  match s.toList with
  | c :: cs => (c.isAlpha || c == '_') && cs.all fun c => c.isAlphanum || c == '_'
  | [] => false

/-- The components of a module name, if every one is plain. Lean's module search joins the
components after the first onto a directory as path segments, so a component such as `..` or
`/abs/path` (written `Std.«/abs/path»`) would load a file from anywhere; a numeric component makes
the search panic. Such names are refused before they reach it. -/
def moduleParts? : Name → Option (List String)
  | .anonymous => some []
  | .str p s => if plainComponent s then (moduleParts? p).map (· ++ [s]) else none
  | .num .. => none

/-- `m` is on the allow list: an entry `A.B` allows exactly that module, `A.B.*` allows it and
every module below it. Compared component by component, never as strings. -/
def allowedImport (allowed : List String) (m : Name) : Bool :=
  match moduleParts? m with
  | none | some [] => false
  | some parts => allowed.any fun a =>
    let pat := a.splitOn "."
    if pat.getLast? == some "*" then parts.take (pat.length - 1) == pat.dropLast
    else parts == pat

/-- `fabcheck --module-axioms <sysroot> <module> <allowedAxioms>`: every theorem the module
declares depends only on allowed axioms (used by the self-test on trusted files, such as
vacuity witnesses). -/
def moduleAxioms (sysroot mod axs : String) : IO UInt32 := do
  let allowedAx := ((axs.splitOn ",").filter (· ≠ "")).map String.toName
  initSearchPath sysroot
  let env ← importModules #[{ module := mod.toName }] {} (trustLevel := 0)
  let some idx := env.getModuleIdx? mod.toName
    | return ← emit { ok := false, code := "F9", detail := s!"module {mod} not loaded" }
  let names := env.header.moduleData[idx.toNat]!.constNames
  let mut all : Array String := #[]
  for n in names do
    if let some (.thmInfo _) := env.find? n then
      let (found, _) ← (collectAxioms n : CoreM (Array Name)).toIO
        { fileName := "<fabcheck>", fileMap := default } { env := env }
      for a in found do
        if !allowedAx.contains a then
          return ← emit { ok := false, code := "F3", axioms := found.map (·.toString),
                          detail := s!"{n} depends on {a}" }
        if !all.contains a.toString then all := all.push a.toString
  emit { ok := true, axioms := all, detail := s!"{names.size} constants" }

/-! ## Decoding the exported submission -/

def maxNodes : Nat := 2000000

namespace Data

def name (j : Json) : Except String Name := do
  let parts ← j.getArr?
  if parts.size > 256 then throw "a name has too many components"
  parts.foldlM (init := Name.anonymous) fun n part => do
    match part with
    | .str s => return .str n s
    | _ => return .num n (← part.getNat?)

def names (j : Json) : Except String (List Name) := do
  (← j.getArr?).toList.mapM name

def node {α : Type} (xs : Array α) (j : Json) : Except String α := do
  let i ← j.getNat?
  match xs[i]? with
  | some x => return x
  | none => throw "a node refers to one that is not before it"

def field (j : Json) (key : String) : Except String Json := j.getObjVal? key
def nat (j : Json) (key : String) : Except String Nat := do (← field j key).getNat?
def flag (j : Json) (key : String) : Except String Bool := do (← field j key).getBool?

def level (levels : Array Level) (j : Json) : Except String Level := do
  match (← j.getArr?).toList with
  | [.str "zero"] => return .zero
  | [.str "succ", a] => return .succ (← node levels a)
  | [.str "max", a, b] => return .max (← node levels a) (← node levels b)
  | [.str "imax", a, b] => return .imax (← node levels a) (← node levels b)
  | [.str "param", n] => return .param (← name n)
  | _ => throw "invalid universe level"

def binder (j : Json) : Except String BinderInfo := do
  match ← j.getNat? with
  | 0 => return .default
  | 1 => return .implicit
  | 2 => return .strictImplicit
  | 3 => return .instImplicit
  | _ => throw "invalid binder kind"

def expr (levels : Array Level) (exprs : Array Expr) (j : Json) : Except String Expr := do
  match (← j.getArr?).toList with
  | [.str "sort", l] => return .sort (← node levels l)
  | [.str "const", n, ls] =>
    return .const (← name n) (← (← ls.getArr?).toList.mapM (node levels))
  | [.str "app", f, a] => return .app (← node exprs f) (← node exprs a)
  | [.str "lam", n, t, b, bi] =>
    return .lam (← name n) (← node exprs t) (← node exprs b) (← binder bi)
  | [.str "forall", n, t, b, bi] =>
    return .forallE (← name n) (← node exprs t) (← node exprs b) (← binder bi)
  | [.str "let", n, t, v, b, nd] =>
    return .letE (← name n) (← node exprs t) (← node exprs v) (← node exprs b) (← nd.getBool?)
  | [.str "proj", n, i, b] => return .proj (← name n) (← i.getNat?) (← node exprs b)
  | [.str "bvar", i] => return .bvar (← i.getNat?)
  | [.str "nat", n] => return .lit (.natVal (← n.getNat?))
  | [.str "str", s] => return .lit (.strVal (← s.getStr?))
  | _ => throw "invalid expression"

def hints (j : Json) : Except String ReducibilityHints := do
  match (← j.getArr?).toList with
  | [.str "abbrev"] => return .abbrev
  | [.str "opaque"] => return .opaque
  | [.str "regular", h] =>
    let h ← h.getNat?
    if h >= 2^32 then throw "invalid reducibility height"
    return .regular h.toUInt32
  | _ => throw "invalid reducibility hints"

def safety (j : Json) : Except String DefinitionSafety := do
  match ← j.getStr? with
  | "safe" => return .safe
  | "unsafe" => return .unsafe
  | "partial" => return .partial
  | _ => throw "invalid definition safety"

def constant (exprs : Array Expr) (j : Json) : Except String ConstantInfo := do
  let base : ConstantVal := {
    name := ← name (← field j "name")
    levelParams := ← names (← field j "params")
    type := ← node exprs (← field j "type") }
  match ← (← field j "kind").getStr? with
  | "axiom" => return .axiomInfo { toConstantVal := base, isUnsafe := ← flag j "unsafe" }
  | "def" => return .defnInfo {
      toConstantVal := base, value := ← node exprs (← field j "value")
      hints := ← hints (← field j "hints"), safety := ← safety (← field j "safety")
      all := ← names (← field j "all") }
  | "theorem" => return .thmInfo {
      toConstantVal := base, value := ← node exprs (← field j "value")
      all := ← names (← field j "all") }
  | "opaque" => return .opaqueInfo {
      toConstantVal := base, value := ← node exprs (← field j "value")
      isUnsafe := ← flag j "unsafe", all := ← names (← field j "all") }
  | "inductive" => return .inductInfo {
      toConstantVal := base, numParams := ← nat j "numParams", numIndices := ← nat j "numIndices"
      all := ← names (← field j "all"), ctors := ← names (← field j "ctors")
      numNested := ← nat j "numNested", isRec := ← flag j "recursive"
      isUnsafe := ← flag j "unsafe", isReflexive := ← flag j "reflexive" }
  | "constructor" => return .ctorInfo {
      toConstantVal := base, induct := ← name (← field j "induct"), cidx := ← nat j "index"
      numParams := ← nat j "numParams", numFields := ← nat j "numFields"
      isUnsafe := ← flag j "unsafe" }
  | "recursor" =>
    let rules ← (← (← field j "rules").getArr?).toList.mapM fun r => do
      return ({ ctor := ← name (← field r "ctor"), nfields := ← nat r "numFields"
                rhs := ← node exprs (← field r "rhs") } : RecursorRule)
    return .recInfo {
      toConstantVal := base, all := ← names (← field j "all"), numParams := ← nat j "numParams"
      numIndices := ← nat j "numIndices", numMotives := ← nat j "numMotives"
      numMinors := ← nat j "numMinors", rules, k := ← flag j "k", isUnsafe := ← flag j "unsafe" }
  | _ => throw "invalid declaration kind"

structure Module where
  imports : Array Name
  constants : Array ConstantInfo

def decode (j : Json) : Except String Module := do
  unless (← nat j "version") == 1 do throw "unsupported data version"
  let imports ← (← (← field j "imports").getArr?).mapM name
  let rawLevels ← (← field j "levels").getArr?
  let rawExprs ← (← field j "exprs").getArr?
  let rawConstants ← (← field j "constants").getArr?
  if rawLevels.size + rawExprs.size + rawConstants.size > maxNodes then
    throw "too many nodes"
  let levels ← rawLevels.foldlM (init := #[]) fun acc node => do
    return acc.push (← level acc node)
  let exprs ← rawExprs.foldlM (init := #[]) fun acc node => do
    return acc.push (← expr levels acc node)
  let constants ← rawConstants.mapM (constant exprs)
  let mut seen : NameSet := {}
  for ci in constants do
    if seen.contains ci.name then throw s!"it declares {ci.name} twice"
    seen := seen.insert ci.name
  return { imports, constants }

end Data

/-! ## The axiom walk -/
/-- Every constant a declaration mentions, with the other members of an inductive family. -/
def usedConstants (ci : ConstantInfo) : Array Name :=
  let exprs : Array Expr := match ci with
    | .defnInfo v => #[v.type, v.value]
    | .thmInfo v => #[v.type, v.value]
    | .opaqueInfo v => #[v.type, v.value]
    | .recInfo v => #[v.type] ++ (v.rules.map RecursorRule.rhs).toArray
    | ci => #[ci.type]
  let base : Array Name := exprs.foldl (fun acc e => acc ++ Expr.getUsedConstants e) #[]
  match ci with
  | .inductInfo v => base ++ v.ctors.toArray ++ v.all.toArray
  | .ctorInfo v => base.push v.induct
  | .recInfo v => base ++ v.all.toArray
  | _ => base

/-- The axioms reachable from `roots` in the environment the kernel built, and the constants
reached that the environment doesn't have (none, after a successful replay). -/
partial def axiomsOf (env : Kernel.Environment) (roots : Array Name) :
    Array Name × Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut axioms : Array Name := #[]
  let mut missing : Array Name := #[]
  let mut stack := roots
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | none => missing := missing.push c
    | some ci =>
      if let .axiomInfo _ := ci then axioms := axioms.push c
      stack := stack ++ usedConstants ci
  return (axioms.qsort Name.lt, missing.qsort Name.lt)

def maxBytes : Nat := 64 * 1024 * 1024

def main (args : List String) : IO UInt32 := do
  if let ["--module-axioms", sysroot, mod, axs] := args then
    return ← moduleAxioms sysroot mod axs
  let [sysroot, json, specMod, target, axs, imps] := args
    | IO.eprintln "usage: fabcheck <sysroot> <Submission.json> <specModule> <target> <axioms> <imports>"
      return 2
  let allowedAx := ((axs.splitOn ",").filter (· ≠ "")).map String.toName
  let allowedImps := specMod :: (imps.splitOn ",").filter (· ≠ "")
  let spec := specMod.toName
  let tgt := target.toName
  -- 1. the data
  if (← System.FilePath.metadata json).byteSize.toNat > maxBytes then
    return ← emit { ok := false, code := "F10", detail := "the compiled submission is too large" }
  let mod ← match (Json.parse (← IO.FS.readFile json)).bind Data.decode with
    | .ok mod => pure mod
    | .error e => return ← emit { ok := false, code := "F10",
                                  detail := s!"the compiled submission is not well-formed: {e}" }
  -- 2. imports
  for i in mod.imports do
    if !allowedImport allowedImps i then
      return ← emit { ok := false, code := "F3", detail := s!"import not allowed: {i}" }
  if !mod.imports.contains spec then
    return ← emit { ok := false, code := "F12",
                    detail := s!"the submission must import {specMod}" }
  -- 3. the pristine environment. Every module must come from the toolchain or, for the spec,
  -- from the directory the grader prepared (defence in depth: step 2 already refuses names
  -- that could point anywhere else).
  initSearchPath sysroot
  let roots ← [(sysroot : System.FilePath) / "lib" / "lean", ← IO.currentDir].mapM fun d => do
    return (← IO.FS.realPath d).toString ++ "/"
  for i in mod.imports do
    let file ← try IO.FS.realPath (← findOLean i) catch _ =>
      return ← emit { ok := false, code := "F10", detail := s!"import {i} not found" }
    unless roots.any (file.toString.startsWith ·) do
      return ← emit { ok := false, code := "F3",
                      detail := s!"import {i} resolves outside the toolchain: {file}" }
  let env ← importModules (mod.imports.map ({ module := · })) {} (trustLevel := 0)
  -- 4. nothing the pristine environment has may be declared again
  let mut consts : Std.HashMap Name ConstantInfo := {}
  for ci in mod.constants do
    if env.contains ci.name || ci.name == `fab_check then
      return ← emit { ok := false, code := "F3",
                      detail := s!"the submission declares {ci.name}, which the pinned environment already has" }
    consts := consts.insert ci.name ci
  for ci in mod.constants do
    if let .inductInfo v := ci then
      for n in v.all do
        unless (consts[n]?.map (· matches .inductInfo _)).getD false do
          return ← emit { ok := false, code := "F10",
                          detail := s!"inductive {ci.name} names {n}, which is not an inductive type here" }
      for n in v.ctors do
        unless (consts[n]?.map (· matches .ctorInfo _)).getD false do
          return ← emit { ok := false, code := "F10",
                          detail := s!"inductive {ci.name} names {n}, which is not a constructor here" }
  -- 5. the kernel replays every declaration
  let kenv ← try
      env.toKernelEnv.replay consts
    catch e =>
      return ← emit { ok := false, code := "F10", detail := s!"the kernel rejected the submission: {e}" }
  -- 6. exactly one answer, and a target of the spec
  let (name, claimed) ← match kenv.find? `Submission.solution, kenv.find? `Submission.refutation with
    | some _, none => pure (`Submission.solution, "HOLDS")
    | none, some _ => pure (`Submission.refutation, "VIOLATED")
    | some _, some _ =>
      return ← emit { ok := false, code := "F12",
                      detail := "declares both Submission.solution and Submission.refutation" }
    | none, none =>
      return ← emit { ok := false, code := "F12",
                      detail := "declares neither Submission.solution nor Submission.refutation" }
  if let some ci := kenv.find? name then
    unless ci.levelParams.isEmpty do
      return ← emit { ok := false, code := "F4", claimed := claimed,
                      detail := s!"{name} is universe-polymorphic; the pinned statement is not" }
  match env.find? tgt, env.getModuleIdxFor? tgt with
  | some _, some idx =>
    if env.header.moduleNames[idx.toNat]! != spec then
      return ← emit { ok := false, code := "F4", claimed := claimed,
                      detail := s!"{tgt} is not declared by {spec}" }
  | _, _ =>
    return ← emit { ok := false, code := "F4", claimed := claimed,
                    detail := s!"{tgt} is not a constant of {spec}" }
  -- 7. the kernel checks the statement
  let goal := if claimed == "HOLDS" then mkConst tgt else mkApp (mkConst ``Not) (mkConst tgt)
  let decl := Declaration.thmDecl
    { name := `fab_check, levelParams := [], type := goal, value := mkConst name }
  let kenv ← match kenv.addDeclCore 0 0 decl (cancelTk? := none) with
    | .ok k => pure k
    | .error _ =>
      return ← emit { ok := false, code := "F4", claimed := claimed,
                      detail := s!"{name} does not prove the pinned statement" }
  -- 8. axioms
  let (found, missing) := axiomsOf kenv #[`fab_check]
  let names := found.map (·.toString)
  let own := found.filter consts.contains
  let bad := found.filter fun a => !consts.contains a && !allowedAx.contains a
  unless own.isEmpty && bad.isEmpty && missing.isEmpty do
    let parts := (own.map fun a => s!"{a} (declared by the submission)") ++ bad.map toString
      ++ missing.map fun a => s!"{a} (not in the environment)"
    return ← emit { ok := false, code := "F3", claimed := claimed, axioms := names,
                    detail := s!"axioms outside the whitelist: {", ".intercalate parts.toList}" }
  emit { ok := true, claimed := claimed, axioms := names }
