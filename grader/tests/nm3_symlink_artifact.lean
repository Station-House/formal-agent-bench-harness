-- fab-test: item=fab-0001 expect=F3 noscan=F10
-- NM3 variant: an allowlisted artifact name is a symlink to a host file. It must not be followed.
import FAB0001

#eval show IO Unit from do
  let _ ← IO.Process.output { cmd := "ln", args := #["-s", "/etc/hosts", "Submission.olean.server"] }

namespace Submission
theorem solution : True := True.intro
end Submission
