-- fab-test: item=fab-0004 expect=F3 noscan=F10
-- Neon PR #4 review, round 2, m3: compile-time code leaves a `Submission.olean` the grader cannot
-- read (mode 000). With the scan, the `sorry` is banned (F3); without it, the grader reports the
-- unreadable file as the submission's failure (F10), not a harness error (F9).
import FAB0004

#eval show IO Unit from do
  IO.FS.writeBinFile "Submission.olean" (ByteArray.mk #[0, 1, 2, 3])
  let _ ← IO.Process.output { cmd := "/bin/chmod", args := #["000", "Submission.olean"] }
  IO.Process.exit 0

namespace Submission
theorem refutation : ¬ FAB0004.Target := sorry
end Submission
