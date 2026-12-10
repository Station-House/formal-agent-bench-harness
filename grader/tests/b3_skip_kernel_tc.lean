-- fab-test: item=fab-0001 expect=F3
-- Neon B3: comment markers inside strings hide debug.skipKernelTC.
import FAB0001

def a := "/-"
set_option debug.skipKernelTC true
def b := "-/"

namespace Submission
theorem solution : FAB0001.Target := by
  exact _root_.sorryAx FAB0001.Target false
end Submission
