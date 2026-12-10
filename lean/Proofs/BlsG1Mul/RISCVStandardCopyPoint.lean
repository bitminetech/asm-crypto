import Proofs.BlsG1Mul.RISCVStandardCopyMemory
import Proofs.BlsG1Double.Representation

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG1Double (pointValue)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg.ARM64 (readWords)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem copy_point (s : CPU) (count : s.reg 7#5 = 18#64)
    (dv : (copyDest s).Valid) (sv : (copySource s).Valid)
    (apart : (copyDest s).Disjoint (copySource s)) :
    pointValue (copyPrefix s 18).mem (s.reg 30#5) = pointValue s.mem (s.reg 29#5) := by
  have word (j : Fin 18) := copy_word s count dv sv apart j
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

#print axioms copy_point
end Crypto.BlsG1Mul.Standard.RISCV64
