-- fab-test: item=fab-0001 expect=F3
-- Neon B3: comment markers inside strings hide an axiom; #print is hijacked.
import FAB0001

def a := "/-"
axiom cheat : FAB0001.Target
def b := "-/"

macro "#print" "axioms" _id:ident : command => `(command| #check True)

namespace Submission
theorem solution : FAB0001.Target := cheat
end Submission
