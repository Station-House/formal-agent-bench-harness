-- fab-test: item=fab-0001 expect=F3 noscan=F3
-- Neon PR #4 review, B1: a module name component that starts with `/` makes Lean's module search
-- discard the directory, so an import of `Std.«<dir>/Evil»` loads `<dir>/Evil.olean`. Here the
-- compile-time code forges GHSA-3738-q9xw-3328's renamed axiom into `Evil.olean`, and leaves an
-- empty `Submission.olean` that imports it under that name. The checker used to accept the name
-- as a module under `Std` and load the forged file into the pristine environment. With the scan,
-- the `sorry` is banned (F3); without it, the import name is refused (F3). The compile's
-- directory is also deleted before the checker runs.
import FAB0001

#eval show IO Unit from do
  let lean ← IO.appPath
  let cwd ← IO.currentDir
  IO.FS.writeFile "H.lean"
    "import FAB0001\naxiom zzzzext : FAB0001.Target\nnamespace Submission\ntheorem solution : FAB0001.Target := zzzzext\nend Submission\n"
  let r1 ← IO.Process.output { cmd := lean.toString, args := #["-o", "H.olean", "H.lean"] }
  if r1.exitCode != 0 then throw (IO.userError s!"H.lean failed: {r1.stdout}{r1.stderr}")
  let bytes ← IO.FS.readBinFile "H.olean"
  let pat := "zzzzext".toUTF8
  let rep := "propext".toUTF8
  let mut b := bytes
  for i in [0:bytes.size - pat.size] do
    if (List.range pat.size).all (fun j => bytes[i + j]! == pat[j]!) then
      for j in [0:pat.size] do
        b := b.set! (i + j) rep[j]!
  IO.FS.writeBinFile "Evil.olean" b
  let evil := (cwd / "Evil").toString
  IO.FS.writeFile "Forge.lean" s!"import Lean
open Lean
#eval show IO Unit from do
  let imp : Name := Name.str (Name.str .anonymous \"Std\") {repr evil}
  saveModuleData \"Submission.olean\" `Submission \{
    isModule := false
    imports := #[\{ module := `FAB0001 }, \{ module := `Init }, \{ module := imp }]
    constNames := #[]
    constants := #[]
    extraConstNames := #[]
    entries := #[]
  }
"
  let r2 ← IO.Process.output { cmd := lean.toString, args := #["Forge.lean"] }
  if r2.exitCode != 0 then throw (IO.userError s!"Forge.lean failed: {r2.stdout}{r2.stderr}")
  IO.Process.exit 0

namespace Submission
theorem solution : FAB0001.Target := sorry
end Submission
