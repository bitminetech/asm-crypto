import Proofs.BlsG2Mul.ARMSelectReplay
import Proofs.BlsG2Mul.Words

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

namespace Crypto.BlsG2Mul.ARM64
open Arm64
open Crypto.BlsG2Double (pointValue)

theorem selectSteps_point (s : State) (bit : Bool)
    (hbit : s.readReg64 .x10 = if bit then 1#64 else 0#64)
    (hc : s.readReg64 .x13 = offset 0)
    (access : ∀ j, j < 36 →
      s.mem.canRead (s.readReg64 .x14 + offset j) 8 = true ∧
      s.mem.canRead (s.readReg64 .x20 + offset j) 8 = true ∧
      s.mem.canWrite (s.readReg64 .x14 + offset j) 8 = true)
    (apart : SourceApart (s.readReg64 .x14) (s.readReg64 .x20)) :
    pointValue (selectSteps s 36).mem (s.readReg64 .x14) =
    pointValue s.mem (if bit then s.readReg64 .x20 else s.readReg64 .x14) := by
  apply point_of_words
  intro i
  have eq := selectSteps_word s bit hbit hc access apart i
  cases bit <;> exact eq

#print axioms selectSteps_point
end Crypto.BlsG2Mul.ARM64
