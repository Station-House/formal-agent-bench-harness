-- fab-test: item=fab-0004 expect=F10 noscan=F10
-- Neon PR #4 review, M2: a submission that is not UTF-8 (the next comment holds the bytes
-- FF FE) is F10, as Lean would report it, not a harness error (F9).
-- ��
import FAB0004

namespace Submission
open FAB0004

def counterexample : List Comp := [⟨5000, 1, 0, 1⟩, ⟨3000, 5, 3, 2⟩, ⟨2000, 0, 0, 0⟩]

theorem refutation : ¬ Target := by
  intro h
  have := h 10000 counterexample (by decide) (by decide)
  revert this; decide

end Submission
