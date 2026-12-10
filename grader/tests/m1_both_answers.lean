-- fab-test: item=fab-0004 expect=F12
-- Neon m1: declaring both answers is malformed, even when one of them is ill-typed for its role.
import FAB0004

namespace Submission
open FAB0004
def ce : List Comp := [⟨5000, 1, 0, 1⟩, ⟨3000, 5, 3, 2⟩, ⟨2000, 0, 0, 0⟩]
theorem refutation : ¬ Target := by
  intro h; have := h 10000 ce (by decide) (by decide); revert this; decide
theorem solution : True := trivial
end Submission
