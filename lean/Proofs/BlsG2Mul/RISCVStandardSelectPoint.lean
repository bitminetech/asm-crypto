import Proofs.BlsG2Mul.RISCVStandardSelectMemory
import Proofs.BlsG2Mul.Words

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG2Double (pointValue)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem selected_word (s : CPU) (bit : Bool) (count : s.reg 30#5 = 36#64)
    (mask : s.reg 5#5 = if bit then -1#64 else 0#64)
    (dv : (dstRegion s).Valid) (sv : (srcRegion s).Valid)
    (apart : (dstRegion s).Disjoint (srcRegion s)) (j : Fin 36) :
    (selectPrefix s 36).mem.read64 (s.reg 28#5 + BitVec.ofNat 64 (8 * j.val)) =
      s.mem.read64 ((if bit then s.reg 29#5 else s.reg 28#5) + BitVec.ofNat 64 (8 * j.val)) := by
  rw [prefix_memory_disjoint s bit count mask dv sv apart 36 (by decide)]
  exact writeWords_word s.mem _ (chosenWord s bit) 36 j.val j.isLt (by decide)

theorem selected_point (s : CPU) (bit : Bool) (count : s.reg 30#5 = 36#64)
    (mask : s.reg 5#5 = if bit then -1#64 else 0#64)
    (dv : (dstRegion s).Valid) (sv : (srcRegion s).Valid)
    (apart : (dstRegion s).Disjoint (srcRegion s)) :
    pointValue (selectPrefix s 36).mem (s.reg 28#5) =
      if bit then pointValue s.mem (s.reg 29#5) else pointValue s.mem (s.reg 28#5) := by
  have h := point_of_words (selected_word s bit count mask dv sv apart)
  cases bit <;> exact h

#print axioms selected_word
#print axioms selected_point
end Crypto.BlsG2Mul.Standard.RISCV64
