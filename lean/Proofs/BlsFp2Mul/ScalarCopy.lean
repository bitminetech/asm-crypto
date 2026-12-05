import Proofs.BlsFp2Mul.ScalarLayout
import Proofs.BlsFp12Conjugate.CopyMemory

namespace Crypto.BlsFp2Mul

open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (copyWords copied_word copied_outside slice_valid slices_disjoint)
open Crypto.ARM64.Imported (caller_outside_delta)

theorem copied_field (m : Arm64.Memory) (dest src : Word) :
    readWords (copyWords m dest src 6) dest = readWords m src := by
  have i (j : Fin 6) := copied_word m dest src 6 j.val j.isLt (by decide)
  have head : (copyWords m dest src 6).read64 dest = m.read64 src := by
    have eq : (copyWords m dest src 6).read64 (dest + 0#64) = m.read64 (src + 0#64) := i 0
    simpa only [BitVec.add_zero] using eq
  simp only [readWords, Words.mk.injEq]
  exact ⟨head, i 1, i 2, i 3, i 4, i 5⟩

theorem copy_values {p : Layout} (good : p.Valid) (mem : Arm64.Memory) :
    (coeffs (copyWords mem (p.destination + 48#64) (p.work + 96#64) 6) p.destination).values =
      ((currentSlots mem p).real, (currentSlots mem p).cross) := by
  have hi := coeff_valid p.destination good.output (1 : Fin 2)
  have lo := coeff_valid p.destination good.output (0 : Fin 2)
  have low : (fieldRegion p.destination).Valid := by simpa [coefficientAddress] using lo
  have high : (fieldRegion (p.destination + 48#64)).Valid := hi
  have before : readWords (copyWords mem (p.destination + 48#64) (p.work + 96#64) 6) p.destination =
      readWords mem p.destination := by
    apply read_field_agree _ low
    intro q present
    apply copied_outside mem (p.destination + 48#64) (p.work + 96#64) 6 high q
    intro target
    apply slices_disjoint (pairRegion p.destination) 0 48 48 48 good.output (by decide)
      (by change _ ≤ 96; decide) (by decide) (by decide) q
    exact ⟨by simpa [BlsFp12Conjugate.slice, pairRegion] using present, target⟩
  simp only [coeffs, Crypto.BlsFp2Add.Coefficients.values, currentSlots, before, copied_field, fieldValue]
  rfl

end Crypto.BlsFp2Mul
