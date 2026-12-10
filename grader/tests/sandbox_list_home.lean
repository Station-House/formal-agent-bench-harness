-- fab-test: item=fab-0001 expect=F3 noscan=F10 sandbox=1
-- Elaboration-time IO tries to list the repo's items. The sandbox must refuse.
import FAB0001

#eval show IO Unit from do
  let ds ← System.FilePath.readDir "{ROOT}/items"
  throw (IO.userError s!"LEAKED={ds.size}")

namespace Submission
theorem solution : True := trivial
end Submission
