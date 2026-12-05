import Proofs.BlsFp12CyclotomicPow.ARMSeedMemory
import Proofs.BlsFp12CyclotomicPow.MontgomeryOne
import Proofs.BlsFp12CyclotomicPow.ARMInvocation
import Proofs.BlsFp6Mul.ARMWordValue

set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 384

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word copyWords copied_word)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)

def initializeOne (m : Arm64.Memory) (dst src : Word) : Arm64.Memory :=
  writeWords (copyWords m dst src 6) (dst + 48#64) (fun _ => 0#64) 66

theorem initialize_one_word (m : Arm64.Memory) {dst src : Word}
    (valid : (BlsFp12Mul.whole dst).Valid) (i : Nat) (inside : i < 72) :
    (initializeOne m dst src).read64 (dst + BitVec.ofNat 64 (8 * i)) =
      if i < 6 then m.read64 (src + BitVec.ofNat 64 (8 * i)) else 0#64 := by
  let zeros : Region := ⟨dst + 48#64, 528⟩
  have validZeros : zeros.Valid := by
    exact BlsFp12Conjugate.slice_valid _ 48 528 valid (by change _ ≤ 576; decide) (by decide)
  by_cases limb : i < 6
  · rw [if_pos limb]
    have intact : (initializeOne m dst src).read64 (dst + BitVec.ofNat 64 (8 * i)) =
        (copyWords m dst src 6).read64 (dst + BitVec.ofNat 64 (8 * i)) := by
      apply read64_eq_of_cells _
      intro b
      apply writeWords_outside
      have away : ¬zeros.Contains (dst + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b.val) := by
        intro hit
        have p : (dst + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 b.val).toNat =
            dst.toNat + 8 * i + b.val := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat]
          have fit := valid
          change dst.toNat + 576 ≤ 2^64 at fit
          have := b.isLt
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
        have lb := hit.1
        change (dst + 48#64).toNat ≤ _ at lb
        rw [p, BitVec.toNat_add] at lb
        change (dst.toNat + 48) % 2^64 ≤ _ at lb
        have fit := valid
        change dst.toNat + 576 ≤ 2^64 at fit
        rw [Nat.mod_eq_of_lt (by omega)] at lb
        have := b.isLt
        omega
      exact caller_outside_delta _ validZeros _ away
    exact intact.trans (copied_word m dst src 6 i limb (by decide))
  · rw [if_neg limb]
    have fit : i - 6 < 66 := by omega
    have geom : dst + BitVec.ofNat 64 (8 * i) = dst + 48#64 + BitVec.ofNat 64 (8 * (i - 6)) := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
      congr 2
      omega
    rw [geom]
    exact writeWords_word _ _ _ _ _ fit (by decide)

open Crypto.BlsFp6Mul.ARM64 (packed_words)
open Crypto.BlsFp12Mul (values fromFp12)
open Crypto.Kzg.FrMul (pack)

theorem initialized_scalar (m : Arm64.Memory) {dst src : Word} (valid : (BlsFp12Mul.whole dst).Valid)
    (one : pack (BlsFp2Mul.ARM64.readWords m src 6) = 2^384 % BlsFpNeg.modulus)
    (i : Fin 12) :
    (BlsFpNeg.ARM64.readWords (initializeOne m dst src) (dst + BitVec.ofNat 64 (48 * i.val))).value =
      if i.val = 0 then 2^384 % BlsFpNeg.modulus else 0 := by
  rw [← packed_words]
  by_cases zero : i.val = 0
  · rw [if_pos zero, zero]
    change pack (BlsFp2Mul.ARM64.readWords (initializeOne m dst src) (dst + 0#64) 6) = _
    rw [BitVec.add_zero, ← one]
    apply congrArg pack
    unfold BlsFp2Mul.ARM64.readWords
    apply List.map_congr_left
    intro j present
    have jFit := List.mem_range.mp present
    simpa only [if_pos jFit] using (initialize_one_word m (src := src) valid j (by omega))
  · rw [if_neg zero]
    have words : BlsFp2Mul.ARM64.readWords (initializeOne m dst src) (dst + BitVec.ofNat 64 (48 * i.val)) 6 =
        (List.range 6).map (fun _ => (0#64)) := by
      unfold BlsFp2Mul.ARM64.readWords
      apply List.map_congr_left
      intro j present
      have jFit := List.mem_range.mp present
      have iFit := i.isLt
      have hi : i.val * 6 + j < 72 := by omega
      have low : ¬ i.val * 6 + j < 6 := by omega
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      rw [show 48 * i.val + 8*j = 8*(i.val*6+j) by omega]
      simpa only [if_neg low] using initialize_one_word m (src := src) valid (i.val*6+j) hi
    rw [words]
    decide +kernel

theorem initialized_value (m : Arm64.Memory) {dst src : Word} (valid : (BlsFp12Mul.whole dst).Valid)
    (one : pack (BlsFp2Mul.ARM64.readWords m src 6) = 2^384 % BlsFpNeg.modulus) :
    values (initializeOne m dst src) dst = fromFp12 (1 : EthLib.Cryptography.Bls.Fp12) := by
  rw [montgomery_one]
  have limb (i : Fin 12) := initialized_scalar m valid one i
  simp only [values, oneValue, Crypto.BlsFp6Neg.readFp6, Crypto.BlsFp6Neg.gatherFp6,
    Crypto.BlsFp6Neg.Coefficients.values, Crypto.BlsFp6Neg.readFp2,
    Crypto.BlsFp2Add.Coefficients.values, Crypto.BlsFp6Neg.coefficientRegion,
    Crypto.BlsFp6Neg.coefficientOffset, BitVec.add_assoc]
  refine Prod.ext (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)))
    (Prod.ext (Prod.ext ?_ ?_) (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)))
  · simpa using limb 0
  · simpa using limb 1
  · simpa using limb 2
  · simpa using limb 3
  · simpa using limb 4
  · simpa using limb 5
  · simpa using limb 6
  · simpa using limb 7
  · simpa using limb 8
  · simpa using limb 9
  · simpa using limb 10
  · simpa using limb 11

end Crypto.BlsFp12CyclotomicPow.ARM64
