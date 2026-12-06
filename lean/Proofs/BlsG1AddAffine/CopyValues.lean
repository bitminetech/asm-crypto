import Proofs.BlsG1AddAffine.Representation
import Proofs.BlsFp12Conjugate.CopyMemory

set_option autoImplicit false

namespace Crypto.BlsG1AddAffine

open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (copyWords copied_word)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem copied_field (m : Arm64.Memory) (dst src : Word) (count field : Nat)
    (fits : field * 6 + 6 ≤ count) (small : 8*count < 2^64) :
    fieldValue (copyWords m dst src count) (dst + BitVec.ofNat 64 (48*field)) =
      fieldValue m (src + BitVec.ofNat 64 (48*field)) := by
  have word (i : Fin 6) :
      (copyWords m dst src count).read64 (dst + BitVec.ofNat 64 (48*field) + BitVec.ofNat 64 (8*i.val)) =
        m.read64 (src + BitVec.ofNat 64 (48*field) + BitVec.ofNat 64 (8*i.val)) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have address : 48*field + 8*i.val = 8*(6*field + i.val) := by omega
    rw [address]
    exact copied_word m dst src count _ (by have := i.isLt; omega) small
  apply congrArg Crypto.BlsFpNeg.Words.value
  unfold readWords
  rw [show (copyWords m dst src count).read64 (dst + BitVec.ofNat 64 (48*field)) =
      m.read64 (src + BitVec.ofNat 64 (48*field)) from by simpa using word 0]
  have numeral (i : Nat) (bound : i < 6) :
      (copyWords m dst src count).read64 (dst + BitVec.ofNat 64 (48*field) + BitVec.ofNat 64 (8*i)) =
        m.read64 (src + BitVec.ofNat 64 (48*field) + BitVec.ofNat 64 (8*i)) := word ⟨i,bound⟩
  exact congr (congr (congr (congr (congr rfl (numeral 1 (by decide))) (numeral 2 (by decide)))
    (numeral 3 (by decide))) (numeral 4 (by decide))) (numeral 5 (by decide))

theorem copied_point (m : Arm64.Memory) (dst src : Word) :
    BlsG1Double.pointValue (copyWords m dst src 18) dst = BlsG1Double.pointValue m src := by
  have x := copied_field m dst src 18 0 (by decide) (by decide)
  have y := copied_field m dst src 18 1 (by decide) (by decide)
  have z := copied_field m dst src 18 2 (by decide) (by decide)
  rw [show BitVec.ofNat 64 (48 * 0) = 0#64 from rfl, BitVec.add_zero, BitVec.add_zero] at x
  exact Prod.ext x (Prod.ext y z)

open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint copied_outside)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp2Mul (read_field_agree)

theorem field_outside_slice {m out : Arm64.Memory} {dst : Word} (extent : (pointRegion dst).Valid)
    (field written : Fin 3) (different : field ≠ written)
    (frame : ∀ p, ¬(slice (pointRegion dst) (48*written.val) 48).Contains p → out.cells p = m.cells p) :
    fieldValue out (dst + BitVec.ofNat 64 (48*field.val)) =
      fieldValue m (dst + BitVec.ofNat 64 (48*field.val)) := by
  have fit (i : Fin 3) : 48*i.val+48 ≤ (pointRegion dst).bytes := by
    change _ ≤ 144
    have := i.isLt
    omega
  have separate : (slice (pointRegion dst) (48*field.val) 48).Disjoint
      (slice (pointRegion dst) (48*written.val) 48) := by
    have distinct : field.val ≠ written.val := fun equal => different (Fin.ext equal)
    by_cases order : field.val < written.val
    · exact slices_disjoint _ _ _ _ _ extent (by omega) (fit written) (by decide) (by decide)
    · exact fun p h => slices_disjoint _ _ _ _ _ extent (by omega) (fit field)
        (by decide) (by decide) p h.symm
  apply congrArg Crypto.BlsFpNeg.Words.value
  apply read_field_agree _ (slice_valid _ _ _ extent (fit field) (by decide : 0 < 48))
  intro p hit
  exact frame p (fun overwrite => separate p ⟨hit,overwrite⟩)

end Crypto.BlsG1AddAffine
