import Proofs.BlsG1Uncompress.RISCVNegStandardReplay

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFpNeg (negateWords ethlibReference)
open Crypto.BlsFpNeg.RISCV64.Standard (memoryWords)
open Crypto.BlsFpNeg.RISCV64.Standard.Actual (genericCode writeResult nthWord)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

attribute [local irreducible] runDecoded genericCode memoryWords writeResult negateWords

theorem standard_neg_words {base : Addr} {s : CPU} (h : StandardNegActual base s) :
    memoryWords (runDecoded genericCode s) (s.reg 11#5) =
      negateWords (memoryWords s (s.reg 10#5)) := by
  have memory := (standard_neg_replay h).2.1
  have word (i : Fin 6) :
      (runDecoded genericCode s).mem.read64 (s.reg 11#5 + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (negateWords (memoryWords s (s.reg 10#5))) i.val := by
    rw [memory, writeResult, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have a := word 0
  have b := word 1
  have c := word 2
  have d := word 3
  have e := word 4
  have f := word 5
  generalize hw : negateWords (memoryWords s (s.reg 10#5)) = answer at *
  cases answer
  simp [memoryWords, nthWord] at a b c d e f ⊢
  exact ⟨a, b, c, d, e, f⟩

theorem standard_neg_value {base : Addr} {s : CPU} (h : StandardNegActual base s) :
    (memoryWords (runDecoded genericCode s) (s.reg 11#5)).value =
      ethlibReference (memoryWords s (s.reg 10#5)).bytes := by
  rw [standard_neg_words h]
  exact (standard_neg_replay h).2.2.2.2.2

end Crypto.BlsG1Uncompress.RISCV64
