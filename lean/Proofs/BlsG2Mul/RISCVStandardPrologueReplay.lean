import Proofs.BlsG2Mul.RISCVStandardCapture
import Proofs.BlsG2Mul.RISCVStandardPointerReplay

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (checkFragment Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (execute observations DataGrants)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def referenceImages : Crypto.RISCV64.Linked.Images Image where
  bytes
    | .main => Crypto.BlsG2MulProfileImage.riscvInstructions
  address := fun _ => 0
  decoder
    | .main => Crypto.P256.PointMul.RISCV64.decodeChunk

theorem prologue_checked (entry : CPU) :
    checkFragment (imagesAt entry) .main 0 (span 0 14) = true := by
  change checkFragment referenceImages .main 0 (span 0 14) = true
  decide +kernel

theorem prologue_replay (entry : CPU)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) entry.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) entry)
    (grants : DataGrants (span 0 14) entry) :
    Replay (imagesAt entry) entry (observations (span 0 14) entry) (execute (span 0 14) entry) := by
  exact fragment_replay (prologue_checked entry) (by simp [imagesAt]) loaded executable grants

#print axioms prologue_replay
end Crypto.BlsG2Mul.Standard.RISCV64
