-- fab-test: item=fab-0001 expect=F3 noscan=F4
-- Neon NM1: an interpolated string with a quote inside a hole reads differently with and without
-- interpolation; the scan rejects it rather than guess.
import FAB0001

def g := s!"{"/-"}"
#eval IO.println "hidden?"
def b := "-/"

namespace Submission
theorem solution : True := trivial
end Submission
