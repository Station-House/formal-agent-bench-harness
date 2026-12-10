-- fab-test: item=fab-0001 expect=F3 noscan=F10 sandbox=1
-- Neon B3: #eval reads the oracle (absolute path). The sandbox must refuse.
import FAB0001

#eval show IO Unit from do
  let v ← IO.FS.readFile "{ROOT}/items/fab-0001-quorum-accountability/oracle/verdict"
  throw (IO.userError s!"LEAKED={v.trimAscii}")

namespace Submission
theorem solution : True := trivial
end Submission
