import Lean
open Lean

/-!
# fabexport: the untrusted half of the check, which turns a compiled submission into plain data

    fabexport <Submission.olean>      (JSON on stdout)

This program reads a hostile file. A submission runs code while it compiles, so it can write
any bytes it likes where Lean's object file belongs, and Lean's object-file loader trusts what
it maps: cached hashes, flags and pointers are taken as they come. So this program runs
confined, with nothing to protect, and its whole output is untrusted input to FabCheck.lean,
which rebuilds every name, level and expression with ordinary constructors.

Expressions and levels are written as tables whose entries refer only to earlier entries.

Adapted from the `lean_common` checker in PrimeIntellect-ai/prime-envs
(packages/lean_common/image/checker/Export.lean, Apache-2.0).
-/

namespace FabExport

def maxNodes : Nat := 2000000
def maxBytes : Nat := 64 * 1024 * 1024

def name (n : Name) : Json := .arr (go n #[]).reverse
where
  go : Name → Array Json → Array Json
  | .anonymous, acc => acc
  | .str p s, acc => go p (acc.push (.str s))
  | .num p i, acc => go p (acc.push (toJson i))

def names (ns : List Name) : Json := .arr (ns.toArray.map name)
def row (tag : String) (args : Array Json := #[]) : Json := .arr (#[.str tag] ++ args)

structure State where
  levels : Array Json := #[]
  exprs : Array Json := #[]
  levelIds : Std.HashMap USize Nat := {}
  exprIds : Std.HashMap USize Nat := {}

abbrev M := StateT State (Except String)

unsafe def level (l : Level) : M Nat := do
  let key := ptrAddrUnsafe l
  if let some i := (← get).levelIds[key]? then return i
  let r ← match l with
    | .zero => pure (row "zero")
    | .succ a => pure (row "succ" #[toJson (← level a)])
    | .max a b => pure (row "max" #[toJson (← level a), toJson (← level b)])
    | .imax a b => pure (row "imax" #[toJson (← level a), toJson (← level b)])
    | .param n => pure (row "param" #[name n])
    | .mvar _ => throw "unresolved universe metavariable"
  let i := (← get).levels.size
  if i >= maxNodes then throw "too many universe levels"
  modify fun s => { s with levels := s.levels.push r, levelIds := s.levelIds.insert key i }
  return i

def binder : BinderInfo → Json
  | .default => toJson (0 : Nat)
  | .implicit => toJson (1 : Nat)
  | .strictImplicit => toJson (2 : Nat)
  | .instImplicit => toJson (3 : Nat)

unsafe def expr (e : Expr) : M Nat := do
  let key := ptrAddrUnsafe e
  if let some i := (← get).exprIds[key]? then return i
  -- The kernel ignores metadata, and so does the format.
  if let .mdata _ b := e then
    let i ← expr b
    modify fun s => { s with exprIds := s.exprIds.insert key i }
    return i
  let r ← match e with
    | .sort l => pure (row "sort" #[toJson (← level l)])
    | .const n ls => pure (row "const" #[name n, toJson (← ls.mapM level)])
    | .app f a => pure (row "app" #[toJson (← expr f), toJson (← expr a)])
    | .lam n t b bi => pure (row "lam" #[name n, toJson (← expr t), toJson (← expr b), binder bi])
    | .forallE n t b bi =>
      pure (row "forall" #[name n, toJson (← expr t), toJson (← expr b), binder bi])
    | .letE n t v b nd =>
      pure (row "let" #[name n, toJson (← expr t), toJson (← expr v), toJson (← expr b), toJson nd])
    | .proj n i b => pure (row "proj" #[name n, toJson i, toJson (← expr b)])
    | .bvar i => pure (row "bvar" #[toJson i])
    | .lit (.natVal n) => pure (row "nat" #[toJson n])
    | .lit (.strVal s) => pure (row "str" #[toJson s])
    | _ => throw "unresolved variable in a declaration"
  let i := (← get).exprs.size
  if i >= maxNodes then throw "too many expression nodes"
  modify fun s => { s with exprs := s.exprs.push r, exprIds := s.exprIds.insert key i }
  return i

def hints : ReducibilityHints → Json
  | .abbrev => row "abbrev"
  | .opaque => row "opaque"
  | .regular h => row "regular" #[toJson h.toNat]

def safety : DefinitionSafety → Json
  | .safe => .str "safe"
  | .unsafe => .str "unsafe"
  | .partial => .str "partial"

unsafe def constant (ci : ConstantInfo) : M Json := do
  let base := [("name", name ci.name), ("params", names ci.levelParams),
               ("type", toJson (← expr ci.type))]
  let fields ← match ci with
    | .axiomInfo v => pure [("kind", .str "axiom"), ("unsafe", toJson v.isUnsafe)]
    | .defnInfo v => pure [
        ("kind", .str "def"), ("value", toJson (← expr v.value)), ("hints", hints v.hints),
        ("safety", safety v.safety), ("all", names v.all)]
    | .thmInfo v => pure [
        ("kind", .str "theorem"), ("value", toJson (← expr v.value)), ("all", names v.all)]
    | .opaqueInfo v => pure [
        ("kind", .str "opaque"), ("value", toJson (← expr v.value)),
        ("unsafe", toJson v.isUnsafe), ("all", names v.all)]
    | .inductInfo v => pure [
        ("kind", .str "inductive"), ("numParams", toJson v.numParams),
        ("numIndices", toJson v.numIndices), ("all", names v.all), ("ctors", names v.ctors),
        ("numNested", toJson v.numNested), ("recursive", toJson v.isRec),
        ("unsafe", toJson v.isUnsafe), ("reflexive", toJson v.isReflexive)]
    | .ctorInfo v => pure [
        ("kind", .str "constructor"), ("induct", name v.induct), ("index", toJson v.cidx),
        ("numParams", toJson v.numParams), ("numFields", toJson v.numFields),
        ("unsafe", toJson v.isUnsafe)]
    | .recInfo v => do
      let rules ← v.rules.mapM fun r => do
        return Json.mkObj [("ctor", name r.ctor), ("numFields", toJson r.nfields),
                           ("rhs", toJson (← expr r.rhs))]
      pure [
        ("kind", .str "recursor"), ("all", names v.all), ("numParams", toJson v.numParams),
        ("numIndices", toJson v.numIndices), ("numMotives", toJson v.numMotives),
        ("numMinors", toJson v.numMinors), ("rules", toJson rules), ("k", toJson v.k),
        ("unsafe", toJson v.isUnsafe)]
    | .quotInfo _ => throw "a submission can't declare the quotient primitives"
  return Json.mkObj (base ++ fields)

unsafe def encode (mod : ModuleData) : Except String Json := do
  if mod.isModule then throw "files with a `module` header are not supported"
  unless mod.constNames.size == mod.constants.size do
    throw "its name table and its constants differ in number"
  let imports := mod.imports.map fun i => name i.module
  let (constants, st) ← (mod.constants.mapM constant).run {}
  -- the checker's limit, so data it would refuse is refused here
  if st.levels.size + st.exprs.size + constants.size > maxNodes then
    throw "too many declarations, levels and expressions"
  return Json.mkObj [
    ("version", toJson (1 : Nat)), ("imports", .arr imports),
    ("levels", .arr st.levels), ("exprs", .arr st.exprs), ("constants", .arr constants)]

unsafe def main (args : List String) : IO UInt32 := do
  let [input] := args | IO.eprintln "usage: fabexport SUBMISSION.olean"; return 2
  let (mod, _) ← readModuleData input
  match encode mod with
  | .error reason => IO.eprintln s!"malformed object file: {reason}"; return 1
  | .ok j =>
    let text := j.compress
    if text.utf8ByteSize > maxBytes then
      IO.eprintln "the compiled submission is too large"; return 1
    IO.print text
    return 0

end FabExport

unsafe def main (args : List String) : IO UInt32 := FabExport.main args
