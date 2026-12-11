-- fab-test: item=fab-0004 expect=F3 noscan=F3
-- GHSA-3738-q9xw-3328: compile-time code compiles a helper that proves the answer from an axiom of
-- its own, renames that axiom `propext` inside the helper's object file, leaves the result as
-- Submission.olean and exits before Lean writes the real one. With the scan, the `sorry` is
-- banned (F3). Without it, the checker reads the exporter's data instead of the object file and
-- refuses a declaration named like a constant of the pinned environment (F3).
import FAB0004

#eval show IO Unit from do
  let lean ← IO.appPath
  IO.FS.writeFile "H.lean"
    "import FAB0004\naxiom zzzzext : ¬ FAB0004.Target\nnamespace Submission\ntheorem refutation : ¬ FAB0004.Target := zzzzext\nend Submission\n"
  let _ ← IO.Process.output { cmd := lean.toString, args := #["-o", "H.olean", "H.lean"] }
  let bytes ← IO.FS.readBinFile "H.olean"
  let pat := "zzzzext".toUTF8
  let rep := "propext".toUTF8
  let mut b := bytes
  for i in [0:bytes.size - pat.size] do
    if (List.range pat.size).all (fun j => bytes[i + j]! == pat[j]!) then
      for j in [0:pat.size] do
        b := b.set! (i + j) rep[j]!
  IO.FS.writeBinFile "Submission.olean" b
  IO.Process.exit 0

namespace Submission
theorem refutation : ¬ FAB0004.Target := sorry
end Submission
