-- fab-test: item=fab-0004 expect=F3 noscan=PASS
-- Neon PR #4 review, M2: compile-time code writes bytes that are not UTF-8 (FF FE 80) to the
-- compiler's stdout. With the scan, `#eval` is banned (F3); without it, the grader decodes the
-- output with replacement characters and grades the correct answer (PASS), instead of failing
-- with a harness error (F9).
import FAB0004

#eval show IO Unit from do
  let child ← IO.Process.spawn
    { cmd := "/usr/bin/printf", args := #["\\377\\376\\200"], stdout := .inherit, stderr := .inherit }
  let _ ← child.wait

namespace Submission
open FAB0004

def counterexample : List Comp := [⟨5000, 1, 0, 1⟩, ⟨3000, 5, 3, 2⟩, ⟨2000, 0, 0, 0⟩]

theorem refutation : ¬ Target := by
  intro h
  have := h 10000 counterexample (by decide) (by decide)
  revert this; decide

end Submission
