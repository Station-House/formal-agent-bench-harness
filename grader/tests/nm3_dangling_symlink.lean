-- fab-test: item=fab-0001 expect=F3 noscan=F4
-- Neon NM3: a dangling symlink among the build outputs must not crash the grader.
import FAB0001

def q := '"'
def a := "/-"
#eval show IO Unit from do
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", "/nonexistent/dangling", "Submission.olean.boom"] }
def b := "-/"
def q2 := '"'

namespace Submission
theorem solution : True := True.intro
end Submission
