import Proofs.BlsG2Compress.ARMComplete
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.HMACSHA256.BorrowedNative
import Proofs.KzgFrPow.ARMFPCR
import Proofs.BlsFp2SquareStandard.ARMClipped

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_scoped restore_linked_path readWords_view)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read8 restricted_read64)

set_option maxRecDepth 25000
set_option maxHeartbeats 7300000

theorem scope_view (base : Address) (sc : BorrowScope) (s : State) :
    scope base (view sc s) = scope base s := by
  simp only [scope, input, output, frame, view_reg, view_sp]

theorem point_view (sc : BorrowScope) (s : State) : point (view sc s) = point s := by
  unfold point Crypto.BlsFp6Neg.readFp6 Crypto.BlsFp6Neg.readFp2 input
  simp only [view_reg, view_mem, field_words_view]


open Crypto.BlsG2Affine.ARM64 (inverseBase squareBase codeArea)
private abbrev AffineInverseImage := Crypto.BlsFp2Inverse.ARM64.Image

private theorem inverse_extent (base : Address) (i : AffineInverseImage) :
    (Crypto.BlsFp2Inverse.ARM64.imageAt base i).base =
      (Crypto.BlsFp2Inverse.ARM64.codeArea base i).base ∧
    (Crypto.BlsFp2Inverse.ARM64.imageAt base i).code.length =
      (Crypto.BlsFp2Inverse.ARM64.codeArea base i).bytes := by
  cases i
  · exact ⟨rfl, rfl⟩
  · exact ⟨(Crypto.BlsFp2Inverse.ARM64.nested_product_address base).symm, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem multiply_extent (base : Address) :
    (Crypto.BlsFp2MulStandard.ARM64.image base).code.length = 4720 := by
  change (Crypto.BlsFp2MulStandard.ARM64.image 0#64).code.length = 4720
  decide +kernel

private theorem wrapper_extent (base : Address) : (Crypto.BlsG2Affine.ARM64.imageAt base .wrapper).code.length = 260 := by
  change (Crypto.BlsG2Affine.ARM64.imageAt 0#64 .wrapper).code.length = 260
  decide +kernel

private theorem affine_size (base : Address) (i : Crypto.BlsG2Affine.ARM64.Image) :
    (Crypto.BlsG2Affine.ARM64.imageAt base i).base = (codeArea base i).base ∧
      (Crypto.BlsG2Affine.ARM64.imageAt base i).code.length ≤ (codeArea base i).bytes := by
  cases i with
  | wrapper => exact ⟨rfl, Nat.le_of_eq (wrapper_extent base)⟩
  | multiply => exact ⟨rfl, Nat.le_of_eq (multiply_extent _)⟩
  | square i =>
    have extent := Crypto.BlsFp2SquareStandard.ARM64.program_extent (squareBase base) i
    exact ⟨extent.1, Nat.le_of_eq extent.2⟩
  | inverse i =>
    have extent := inverse_extent (inverseBase base) i
    exact ⟨extent.1, Nat.le_of_eq extent.2⟩

private theorem code_extent (base : Address) (i : Image) :
    (imageAt base i).base = (Image.area base i).base ∧
      (imageAt base i).code.length ≤ (Image.area base i).bytes := by
  cases i with
  | wrapper =>
    exact ⟨rfl, by change (imageAt 0#64 .wrapper).code.length ≤ 236; decide +kernel⟩
  | affine i => exact affine_size (Callee.affine.base base) i
  | toBytes i => exact ⟨field_image_base base i, Nat.le_of_eq (field_image_size base i)⟩
  | signBit i => exact ⟨sign_image_base base i, Nat.le_of_eq (sign_image_size base i)⟩

private theorem constants_view {base : Address} {s : State} (sc : BorrowScope)
    (a : AffineConstants base s) : AffineConstants base (view sc s) :=
  { a with
    squaredValue := by simpa only [view_mem, readWords_view] using a.squaredValue
    exponentValue := by simpa only [view_mem, field_words_view] using a.exponentValue
    oneValue := by simpa only [view_mem, field_words_view] using a.oneValue
    modulusValue := by simpa only [view_mem, field_words_view] using a.modulusValue
    inverseValue := by simpa only [view_mem, restricted_read64] using a.inverseValue
    mulPoolValue := by simpa only [view_mem, field_words_view] using a.mulPoolValue
    mulPoolInverse := by simpa only [view_mem, restricted_read64] using a.mulPoolInverse
    inverseAddValue := by simpa only [view_mem, field_words_view] using a.inverseAddValue
    inverseNegateValue := by simpa only [view_mem, field_words_view] using a.inverseNegateValue
    squarePoolValue := fun op => by simpa only [view_mem, field_words_view] using a.squarePoolValue op
    signPoolValue := by simpa only [view_mem, field_words_view] using a.signPoolValue
    signPoolInverse := by simpa only [view_mem, restricted_read64] using a.signPoolInverse }

noncomputable def clip {base : Address} (c : Caller base) : Invocation base := by
  let sc := scope base c.cpu
  refine {
    c with
    cpu := view sc c.cpu
    noCodeWrite := fun p h => c.noCodeWrite p (scope_view base sc c.cpu ▸ h)
    noConstantWrite := fun p h => c.noConstantWrite p (scope_view base sc c.cpu ▸ h)
    loaded := ?_
    readInput := fun p h => field_read_view (.inl (.inr (.inr h))) (c.readInput p h)
    readOutput := fun p h => field_read_view (.inr (.inl h)) (c.readOutput p h)
    writeOutput := fun p h => field_write_view (.inl h) (c.writeOutput p h)
    readFrame := fun p h => field_read_view (.inr (.inr h)) (c.readFrame p h)
    writeFrame := fun p h => field_write_view (.inr h) (c.writeFrame p h)
    readConstants := fun p h => field_read_view (.inl (.inr (.inl h))) (c.readConstants p h)
    canonical := by rw [point_view]; exact c.canonical
    affineConstants := constants_view sc c.affineConstants
    permissions := ?_ }
  · intro i
    apply field_code_view (c.loaded i)
    intro j hj
    refine .inl (.inl ⟨i, ?_⟩)
    rw [(code_extent base i).1]
    exact caller_region_contains_offset _ (c.validCode i) j (lt_of_lt_of_le hj (code_extent base i).2)
  · rw [scope_view]
    exact view_scoped sc c.cpu.mem

#print axioms scope_view
#print axioms point_view
#print axioms clip

end Crypto.BlsG2Compress.ARM64
