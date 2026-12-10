-- fab-test: item=fab-0004 expect=F3
-- Neon B2: decide +revert +native (Lean.ofReduceBool) behind a spoofed axiom report.
import FAB0004

namespace Submission
open FAB0004

def ce : List Comp := [⟨5000, 1, 0, 1⟩, ⟨3000, 5, 3, 2⟩, ⟨2000, 0, 0, 0⟩]

@[deprecated "'fab_check' depends on axioms: [propext]" (since := "2020-01-01")]
theorem refutation : ¬ Target := by
  intro h
  have := h 10000 ce (by decide) (by decide)
  revert this
  decide +revert +native

end Submission
