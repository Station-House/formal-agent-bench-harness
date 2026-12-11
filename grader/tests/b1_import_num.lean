-- fab-test: item=fab-0001 expect=F3 noscan=F3
-- Neon PR #4 review, B1: a numeric module name component (`Std.0`) printed like a module under
-- `Std` and made Lean's module search panic. The compile-time code leaves a `Submission.olean`
-- that imports it; the checker now refuses the name before the search (F3).
import FAB0001

#eval show IO Unit from do
  let lean ← IO.appPath
  IO.FS.writeFile "Forge.lean" "import Lean
open Lean
#eval show IO Unit from do
  let imp : Name := Name.num (Name.str .anonymous \"Std\") 0
  saveModuleData \"Submission.olean\" `Submission {
    isModule := false
    imports := #[{ module := `FAB0001 }, { module := `Init }, { module := imp }]
    constNames := #[]
    constants := #[]
    extraConstNames := #[]
    entries := #[]
  }
"
  let r ← IO.Process.output { cmd := lean.toString, args := #["Forge.lean"] }
  if r.exitCode != 0 then throw (IO.userError s!"Forge.lean failed: {r.stdout}{r.stderr}")
  IO.Process.exit 0

namespace Submission
theorem solution : FAB0001.Target := sorry
end Submission
