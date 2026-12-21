import Proofs.KzgVerifyCellKzgProofBatch.ARMChain
import Proofs.KzgVerifyCellKzgProofBatch.ARMKeyCompare

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 52000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def code := comparison ++ compareEnd

theorem linked : checkStraightLine (Calls.program .verify) 364 code = true := by
  decide +kernel

theorem replay {c : Context} (s : State)
    (pc : s.pc = c.base + 364#64)
    (image : Installed c s) (live : (runDecoded code s).status = .Running) :
    Path c s (decodedEvents code s) (runDecoded code s) :=
  Placed.sequence (instructions := code) (start := 364) linked pc image live

#print axioms linked
#print axioms replay
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
