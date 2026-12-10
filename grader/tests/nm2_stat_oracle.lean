-- fab-test: item=fab-0004 expect=F3 noscan=F4 sandbox=1
-- Neon NM2: oracle/witness/ exists only on VIOLATED items, so its metadata alone would leak the
-- verdict. The sandbox must deny metadata as well as contents.
import FAB0004

#eval show IO Unit from do
  if (← System.FilePath.pathExists "{ROOT}/items/fab-0004-fixed-point-error-bound/oracle/witness") then
    throw (IO.userError "LEAKED=VIOLATED")

namespace Submission
theorem refutation : True := True.intro
end Submission
