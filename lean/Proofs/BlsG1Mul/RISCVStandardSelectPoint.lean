import Proofs.BlsG1Mul.RISCVStandardSelectMemory
import Proofs.BlsG1Double.Representation

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Double (pointValue)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem selected_word (s : CPU) (bit : Bool) (count : s.reg 30#5 = 18#64)
    (mask : s.reg 5#5 = if bit then -1#64 else 0#64)
    (dv : (dstRegion s).Valid) (sv : (srcRegion s).Valid)
    (apart : (dstRegion s).Disjoint (srcRegion s)) (j : Fin 18) :
    (selectPrefix s 18).mem.read64 (s.reg 28#5 + BitVec.ofNat 64 (8 * j.val)) =
      s.mem.read64 ((if bit then s.reg 29#5 else s.reg 28#5) + BitVec.ofNat 64 (8 * j.val)) := by
  rw [prefix_memory_disjoint s bit count mask dv sv apart 18 (by decide)]
  exact writeWords_word s.mem _ (chosenWord s bit) 18 j.val j.isLt (by decide)

theorem selected_point (s : CPU) (bit : Bool) (count : s.reg 30#5 = 18#64)
    (mask : s.reg 5#5 = if bit then -1#64 else 0#64)
    (dv : (dstRegion s).Valid) (sv : (srcRegion s).Valid)
    (apart : (dstRegion s).Disjoint (srcRegion s)) :
    pointValue (selectPrefix s 18).mem (s.reg 28#5) =
      if bit then pointValue s.mem (s.reg 29#5) else pointValue s.mem (s.reg 28#5) := by
  cases bit
  all_goals
    have word (j : Fin 18) := selected_word s _ count mask dv sv apart j
    try simp only [if_false, if_true] at word
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    have h4 := word 4
    have h5 := word 5
    have h6 := word 6
    have h7 := word 7
    have h8 := word 8
    have h9 := word 9
    have h10 := word 10
    have h11 := word 11
    have h12 := word 12
    have h13 := word 13
    have h14 := word 14
    have h15 := word 15
    have h16 := word 16
    have h17 := word 17
    simp [BitVec.add_assoc] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17
    simp [pointValue, fieldValue, readWords, BitVec.add_assoc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]

#print axioms selected_word
#print axioms selected_point
end Crypto.BlsG1Mul.Standard.RISCV64
