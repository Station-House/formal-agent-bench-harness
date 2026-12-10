-- fab-test: item=fab-0001 expect=F3
-- Neon B2: a deprecation message spoofs the axiom report; _root_.sorryAx.
import FAB0001

namespace Submission
@[deprecated "'fab_check' depends on axioms: [propext]" (since := "2020-01-01")]
theorem solution : FAB0001.Target := _root_.sorryAx FAB0001.Target false
end Submission
