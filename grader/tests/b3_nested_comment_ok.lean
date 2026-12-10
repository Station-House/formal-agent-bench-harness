-- fab-test: item=fab-0004 expect=PASS
-- Neon B3: a banned word inside a nested comment must not be rejected.
import FAB0004

/- outer /- inner -/ sorry -/

namespace Submission
open FAB0004
def ce : List Comp := [⟨5000, 1, 0, 1⟩, ⟨3000, 5, 3, 2⟩, ⟨2000, 0, 0, 0⟩]
theorem refutation : ¬ Target := by
  intro h; have := h 10000 ce (by decide) (by decide); revert this; decide
end Submission
