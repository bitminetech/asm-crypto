import Proofs.AES128CTR.RISCV64OperandGrants
import Proofs.BlsG2InSubgroup.RISCVBlocks

set_option autoImplicit false
namespace Crypto.BlsG2InSubgroup.RISCV64
open Crypto.RISCV64 (CPU Reg Access)
open Crypto.RISCV64.Linked (checkFragment Replay fragment_replay)
open Crypto.AES128CTR.RISCV64 (FixedOperands)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants execute dataGrants_append observations)
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

private def referenceImages : Crypto.RISCV64.Linked.Images Image where
  bytes
    | .main => Crypto.BlsG2InSubgroupImage.riscvInstructions
  address := fun _ => 0
  decoder
    | .main => Crypto.P256.PointMul.RISCV64.decodeChunk

theorem boundary (s : CPU) :
    checkFragment (imagesAt s) .main 24 savePointers = true ∧
    checkFragment (imagesAt s) .main 70 finish = true := by
  change checkFragment referenceImages .main 24 savePointers = true ∧
    checkFragment referenceImages .main 70 finish = true
  decide +kernel

private theorem check_same (s : CPU) (off : Nat) (ops : List Crypto.X25519.Invert.RISCV64.Op) :
    checkFragment (imagesAt s) .main off ops = checkFragment referenceImages .main off ops := by
  induction ops generalizing off with
  | nil => rfl
  | cons op rest ih =>
    rw [checkFragment, checkFragment, ih]
    rfl

theorem sites (s : CPU) : ∀ n : Site,
    checkFragment (imagesAt s) .main (startOffset n.val) (block n) = true ∧
    startOffset (n.val+1) = callOffset n + 4 ∧ startOffset n.val ≤ callOffset n := by
  simp only [check_same]
  decide +kernel

theorem start_checked (s : CPU) : checkFragment (imagesAt s) .main 0 start = true := by
  rw [check_same]
  decide +kernel

#print axioms sites
end Crypto.BlsG2InSubgroup.RISCV64
