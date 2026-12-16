import Proofs.BlsG2Mul.RISCVStandardCopyMemory
import Proofs.BlsG2Mul.Words

namespace Crypto.BlsG2Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.BlsG2Double (pointValue)
open Crypto.BlsFpNeg.ARM64 (readWords)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem copy_point (s : CPU) (count : s.reg 7#5 = 36#64)
    (dv : (copyDest s).Valid) (sv : (copySource s).Valid)
    (apart : (copyDest s).Disjoint (copySource s)) :
    pointValue (copyPrefix s 36).mem (s.reg 30#5) = pointValue s.mem (s.reg 29#5) := by
  exact point_of_words (copy_word s count dv sv apart)

#print axioms copy_point
end Crypto.BlsG2Mul.Standard.RISCV64
