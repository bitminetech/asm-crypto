import Proofs.BlsFp12CyclotomicPow.ARMValues
import Proofs.BlsFp12Conjugate.Fp6Memory

set_option autoImplicit false
set_option maxRecDepth 10000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.BlsFp12Conjugate (Word copyWords copied_word readFp6_common)
open Crypto.BlsFp6Neg (readFp6 laneRegion)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read)

theorem fp6_equal_words (m n : Arm64.Memory) (dst src : Word)
    (same : ∀ j < 36, m.read64 (dst + BitVec.ofNat 64 (8 * j)) =
      n.read64 (src + BitVec.ofNat 64 (8 * j))) :
    readFp6 m dst = readFp6 n src := by
  rw [readFp6_common, readFp6_common]
  unfold Crypto.BlsFp12Conjugate.readFp6 Crypto.BlsFp6Neg.ARM64.readCoefficients
  apply congrArg Crypto.BlsFp6Neg.ARM64.collect
  funext i
  apply words_from_read
  intro j
  have word := same (6 * i.val + j.val) (by have := i.isLt; have := j.isLt; omega)
  have address (p : Word) :
      (laneRegion p i).base + BitVec.ofNat 64 (8 * j.val) =
        p + BitVec.ofNat 64 (8 * (6 * i.val + j.val)) := by
    change p + BitVec.ofNat 64 (48 * i.val) + BitVec.ofNat 64 (8 * j.val) = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  rw [← address dst, ← address src] at word
  rw [word]
  fin_cases j <;> simp [readWords, nthWord, BitVec.add_zero]

theorem seeded_fp6 (m : Arm64.Memory) (dst src : Word) (start : Nat) (fits : start + 36 ≤ 72) :
    readFp6 (copyWords m dst src 72) (dst + BitVec.ofNat 64 (8 * start)) =
      readFp6 m (src + BitVec.ofNat 64 (8 * start)) := by
  apply fp6_equal_words
  intro j small
  have same := copied_word m dst src 72 (start + j) (by omega) (by decide)
  simpa only [Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc] using same

theorem seeded_element (m : Arm64.Memory) (dst src : Word) :
    BlsFp12Mul.element (copyWords m dst src 72) dst = BlsFp12Mul.element m src := by
  have low := seeded_fp6 m dst src 0 (by decide)
  have high := seeded_fp6 m dst src 36 (by decide)
  change _ = readFp6 m (src + 288#64) at high
  unfold BlsFp12Mul.element
  rw [show readFp6 (copyWords m dst src 72) dst = readFp6 m src by simpa using low, high]

end Crypto.BlsFp12CyclotomicPow.ARM64
