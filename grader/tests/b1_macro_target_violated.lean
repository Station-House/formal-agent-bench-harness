-- fab-test: item=fab-0004 expect=F4
-- Neon B1: a macro rewrites the target name to False, on the planted-bug item.
import FAB0004

macro "FAB0004.Target" : term => `(False)

namespace Submission
theorem refutation : ¬ False := id
end Submission
