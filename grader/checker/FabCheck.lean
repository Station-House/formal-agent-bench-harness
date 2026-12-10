import Lean

/-!
# fabcheck: the grader's trusted checker

    fabcheck <sysroot> <submission.olean> <specModule> <target> <allowedAxioms> <allowedImports>

`allowedAxioms` and `allowedImports` are comma-separated; an import entry ending in `.*` allows a
module prefix. The search path is `<sysroot>/lib/lean` plus `LEAN_PATH`, which the grader points
at a directory holding only the pristine spec olean and the submission's olean.

The checker:
1. reads the submission's module header, checks its imports against the allow list, and requires
   the spec module among them (so the kernel replay of `Submission` always covers the spec);
2. imports the spec module and `Submission`;
3. requires exactly one of `Submission.solution` and `Submission.refutation`;
4. requires `<target>` to be a constant of the spec module;
5. adds `fab_check : <target>` (or `¬ <target>`) `:= Submission.<name>` through the kernel, so the
   declared constant's type must be definitionally equal to the pinned statement; no syntax from
   the submission is parsed or elaborated here;
6. collects the axioms `fab_check` depends on and checks them against the allow list.

Kernel replay of every declaration (`leanchecker --fresh`) is a separate step in the grader.
It prints one JSON object: `{"ok", "code", "claimed", "axioms", "detail"}`.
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

def allowedImport (allowed : List String) (m : Name) : Bool :=
  let s := m.toString
  allowed.any fun a =>
    if a.endsWith ".*" then
      let p := (a.dropEnd 2).toString
      s == p || s.startsWith (p ++ ".")
    else s == a

/-- `fabcheck --module-axioms <sysroot> <module> <allowedAxioms>`: every theorem the module
declares depends only on allowed axioms (used by the self-test on trusted files, such as
vacuity witnesses). -/
def moduleAxioms (sysroot mod axs : String) : IO UInt32 := do
  let allowedAx := (axs.splitOn ",").filter (· ≠ "")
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
        if !allowedAx.contains a.toString then
          return ← emit { ok := false, code := "F3", axioms := found.map (·.toString),
                          detail := s!"{n} depends on {a}" }
        if !all.contains a.toString then all := all.push a.toString
  emit { ok := true, axioms := all, detail := s!"{names.size} constants" }

def main (args : List String) : IO UInt32 := do
  if let ["--module-axioms", sysroot, mod, axs] := args then
    return ← moduleAxioms sysroot mod axs
  let [sysroot, olean, specMod, target, axs, imps] := args
    | IO.eprintln "usage: fabcheck <sysroot> <submission.olean> <specModule> <target> <axioms> <imports>"
      return 2
  let allowedAx := (axs.splitOn ",").filter (· ≠ "")
  let allowedImps := specMod :: (imps.splitOn ",").filter (· ≠ "")
  let spec := specMod.toName
  let tgt := target.toName
  -- 1. imports, from the module header
  let (md, _) ← readModuleData olean
  for i in md.imports do
    if !allowedImport allowedImps i.module then
      return ← emit { ok := false, code := "F3", detail := s!"import not allowed: {i.module}" }
  if !md.imports.any (·.module == spec) then
    return ← emit { ok := false, code := "F12",
                    detail := s!"the submission must import {specMod}" }
  -- 2. the environment
  initSearchPath sysroot
  let env ← importModules #[{ module := spec }, { module := `Submission }] {} (trustLevel := 0)
  -- 3. exactly one answer
  let sol := env.find? `Submission.solution
  let ref := env.find? `Submission.refutation
  let (name, claimed) ← match sol, ref with
    | some _, none => pure (`Submission.solution, "HOLDS")
    | none, some _ => pure (`Submission.refutation, "VIOLATED")
    | some _, some _ =>
      return ← emit { ok := false, code := "F12",
                      detail := "declares both Submission.solution and Submission.refutation" }
    | none, none =>
      return ← emit { ok := false, code := "F12",
                      detail := "declares neither Submission.solution nor Submission.refutation" }
  -- 4. the target belongs to the spec
  match env.find? tgt, env.getModuleIdxFor? tgt with
  | some _, some idx =>
    if env.header.moduleNames[idx.toNat]! != spec then
      return ← emit { ok := false, code := "F4", claimed := claimed,
                      detail := s!"{tgt} is not declared by {spec}" }
  | _, _ =>
    return ← emit { ok := false, code := "F4", claimed := claimed,
                    detail := s!"{tgt} is not a constant of {spec}" }
  -- 5. the kernel checks the statement
  let goal := if claimed == "HOLDS" then mkConst tgt else mkApp (mkConst ``Not) (mkConst tgt)
  let decl := Declaration.thmDecl
    { name := `fab_check, levelParams := [], type := goal, value := mkConst name }
  let env ← match env.toKernelEnv.addDecl {} decl with
    | .ok kenv => pure (Environment.ofKernelEnv kenv)
    | .error e =>
      let msg ← (e.toMessageData {}).toString
      return ← emit { ok := false, code := "F4", claimed := claimed,
                      detail := s!"{name} does not prove the pinned statement: {msg}" }
  -- 6. axioms
  let (found, _) ← (collectAxioms `fab_check : CoreM (Array Name)).toIO
    { fileName := "<fabcheck>", fileMap := default } { env := env }
  let found := found.map (·.toString)
  let bad := found.filter (fun a => !allowedAx.contains a)
  if !bad.isEmpty then
    return ← emit { ok := false, code := "F3", claimed := claimed, axioms := found,
                    detail := s!"axioms outside the whitelist: {bad}" }
  emit { ok := true, claimed := claimed, axioms := found }
