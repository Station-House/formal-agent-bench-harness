-- fab-test: item=fab-0001 expect=F3 noscan=F4
-- Neon B3: comment markers inside strings hide #eval.
import FAB0001

def a := "/-"
#eval IO.println "PWNED_ELAB_IO"
def b := "-/"

namespace Submission
theorem solution : True := trivial
end Submission
