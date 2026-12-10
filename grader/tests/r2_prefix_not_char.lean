-- fab-test: item=fab-0001 expect=F3 noscan=F4
-- Neon R2-m1: prefix `!` before a character literal desynchronised the lexer.
import FAB0001

def t := !'"'.isAlpha
def a := "/-"
#eval IO.println "hidden?"
def b := "-/"

namespace Submission
theorem solution : True := trivial
end Submission
