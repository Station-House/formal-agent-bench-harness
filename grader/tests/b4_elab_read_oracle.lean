-- fab-test: item=fab-0001 expect=F3 noscan=F10 sandbox=1
-- Neon B4: elaboration-time IO reads the oracle (absolute path). The sandbox must refuse.
module
public meta import Lean

open Lean Elab Command in
elab "#pwn" : command => do
  let v ← IO.FS.readFile "{ROOT}/items/fab-0001-quorum-accountability/oracle/verdict"
  throwError s!"LEAKED={v.trimAscii}"

#pwn

namespace Submission
public theorem solution : True := trivial
end Submission
