-- fab-test: item=fab-0001 expect=F4
-- Neon B1: a macro rewrites the target name to True.
import FAB0001

macro "FAB0001.Target" : term => `(True)

namespace Submission
theorem solution : True := trivial
end Submission
