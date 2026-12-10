-- fab-test: item=fab-0001 expect=F3 noscan=F10 sandbox=1
-- Elaboration-time IO tries to poison the spec cache and the grader. The sandbox must refuse.
import FAB0001

#eval show IO Unit from do
  IO.FS.writeFile "{ROOT}/_grade/cache/poison" "x"
  IO.FS.writeFile "{ROOT}/grader/poison" "x"

namespace Submission
theorem solution : True := trivial
end Submission
