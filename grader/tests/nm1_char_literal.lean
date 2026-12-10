-- fab-test: item=fab-0001 expect=F3 noscan=F4
-- Neon NM1: a character literal '"' desynchronised the comment stripper and hid #eval.
import FAB0001

def q := '"'
def a := "/-"
#eval IO.println "BYPASSED_STRIP_COMMENTS"
def b := "-/"
def q2 := '"'

namespace Submission
theorem solution : True := trivial
end Submission
