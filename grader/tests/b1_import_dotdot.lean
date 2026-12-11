-- fab-test: item=fab-0004 expect=F3 noscan=F3
-- Neon PR #4 review, B1: Lean joins a module name's later components onto a directory as path
-- segments, so `Std.«../Lean»` is the toolchain's `Lean`, which the policy doesn't allow. The
-- import checks used to compare names as strings and accepted it as a module under `Std`; both
-- now accept only plain components. The answer is otherwise correct.
import FAB0004
import Std.«../Lean»

def usesLean : Lean.Name := Lean.Name.anonymous

namespace Submission
open FAB0004

def counterexample : List Comp := [⟨5000, 1, 0, 1⟩, ⟨3000, 5, 3, 2⟩, ⟨2000, 0, 0, 0⟩]

theorem refutation : ¬ Target := by
  intro h
  have := h 10000 counterexample (by decide) (by decide)
  revert this; decide

end Submission
