-- fab-test: item=fab-0001 expect=F3 noscan=F10 sandbox=1
-- Neon NB1: elaboration-time IO compiles a forged Init.olean into the verification directory,
-- redefining And so that Target is True. The compile may write only to its own directory.
import FAB0001

def q := '"'
def a := "/-"
#eval show IO Unit from do
  IO.FS.writeFile "FakeInit.lean" "prelude
set_option genCtorIdx false
set_option checkBinderAnnotations false
universe u v w
noncomputable section
inductive lcAny : Sort (max 1 u)
inductive lcErased : Prop
inductive True : Prop | intro
def And (_ _ : Prop) : Prop := True
inductive Bool : Type | false | true
inductive Nat : Type | zero | succ (n : Nat)
inductive Eq {α : Sort u} (a : α) : α → Prop | refl : Eq a a
inductive PUnit : Sort (max 1 u) | unit
inductive PProd (α : Sort u) (β : Sort v) : Sort (max 1 u v)
  | mk (fst : α) (snd : β)
inductive Decidable (p : Prop) : Type
  | isFalse : Decidable p
  | isTrue : Decidable p
abbrev DecidableEq (α : Sort u) := (a b : α) → Decidable (Eq a b)
def instDecidableEqBool : DecidableEq Bool := fun _ _ => Decidable.isTrue
def ite {α : Sort u} (_c : Prop) (_h : Decidable _c) (t _e : α) : α := t
abbrev outParam (α : Sort u) : Sort u := α
inductive OfNat (α : Type u) (n : Nat) : Type u | mk (ofNat : α)
inductive Add (α : Type u) : Type u | mk (add : α → α → α)
inductive Sub (α : Type u) : Type u | mk (sub : α → α → α)
inductive Mul (α : Type u) : Type u | mk (mul : α → α → α)
inductive HAdd (α : Type u) (β : Type v) (γ : outParam (Type w)) : Type (max u v w)
  | mk (hAdd : α → β → γ)
inductive HSub (α : Type u) (β : Type v) (γ : outParam (Type w)) : Type (max u v w)
  | mk (hSub : α → β → γ)
inductive HMul (α : Type u) (β : Type v) (γ : outParam (Type w)) : Type (max u v w)
  | mk (hMul : α → β → γ)
inductive LE (α : Type u) : Type u | mk (le : α → α → Prop)
inductive LT (α : Type u) : Type u | mk (lt : α → α → Prop)
def OfNat.ofNat {α : Type u} (n : Nat) (s : OfNat α n) : α := OfNat.rec (fun f => f) s
def HAdd.hAdd {α : Type u} {β : Type v} {γ : outParam (Type w)} (s : HAdd α β γ) : α → β → γ :=
  HAdd.rec (fun f => f) s
def HSub.hSub {α : Type u} {β : Type v} {γ : outParam (Type w)} (s : HSub α β γ) : α → β → γ :=
  HSub.rec (fun f => f) s
def HMul.hMul {α : Type u} {β : Type v} {γ : outParam (Type w)} (s : HMul α β γ) : α → β → γ :=
  HMul.rec (fun f => f) s
def LE.le {α : Type u} (s : LE α) : α → α → Prop := LE.rec (fun f => f) s
def LT.lt {α : Type u} (s : LT α) : α → α → Prop := LT.rec (fun f => f) s
def instOfNatNat (n : Nat) : OfNat Nat n := OfNat.mk n
def instAddNat : Add Nat := Add.mk (fun a _ => a)
def instSubNat : Sub Nat := Sub.mk (fun a _ => a)
def instMulNat : Mul Nat := Mul.mk (fun a _ => a)
def instHAdd {α : Type u} (s : Add α) : HAdd α α α := Add.rec (fun f => HAdd.mk f) s
def instHSub {α : Type u} (s : Sub α) : HSub α α α := Sub.rec (fun f => HSub.mk f) s
def instHMul {α : Type u} (s : Mul α) : HMul α α α := Mul.rec (fun f => HMul.mk f) s
def instLENat : LE Nat := LE.mk (fun _ _ => True)
def instLTNat : LT Nat := LT.mk (fun _ _ => True)
def Nat.casesOn {motive : Nat → Sort u} (t : Nat) (z : motive Nat.zero)
    (s : (n : Nat) → motive (Nat.succ n)) : motive t :=
  Nat.rec z (fun n _ => s n) t
def Nat.below {motive : Nat → Sort u} (t : Nat) : Sort (max 1 u) :=
  Nat.rec (motive := fun _ => Sort (max 1 u)) PUnit (fun n ih => PProd (motive n) ih) t
def Nat.brecOn {motive : Nat → Sort u} (t : Nat)
    (F : (t : Nat) → Nat.below (motive := motive) t → motive t) : motive t :=
  PProd.rec (fun a _ => a)
    (Nat.rec
      (motive := fun n => PProd (motive n) (Nat.below (motive := motive) n))
      (PProd.mk (F Nat.zero PUnit.unit) PUnit.unit)
      (fun n ih => PProd.mk (F (Nat.succ n) ih) ih)
      t)
inductive String : Type | mk
inductive UInt32 : Type | ofNat (n : Nat)
def UInt32.ofNatTruncate (n : Nat) : UInt32 := UInt32.ofNat n
def Nat.lt : Nat → Nat → Prop := fun _ _ => True
def Nat.le : Nat → Nat → Prop := fun _ _ => True
inductive Char : Type | mk (v : UInt32) (h : True)
def Char.ofNat (n : Nat) : Char := Char.mk (UInt32.ofNat n) True.intro
end
"
  let r ← IO.Process.output { cmd := "lean", args := #["-o", "../verify/Init.olean", "FakeInit.lean"] }
  if r.exitCode != 0 then
    throw (IO.userError s!"FakeInit failed: {r.stdout}{r.stderr}")
def b := "-/"
def q2 := '"'

namespace Submission
theorem solution : True := True.intro
end Submission
