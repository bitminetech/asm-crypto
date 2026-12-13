import Proofs.BlsFp2Inverse.ARMInvocation
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64 view_read_coefficients)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem view_layout (sc : BorrowScope) (s : State) : layout (view sc s) = layout s := rfl

theorem view_scope (base : Address) (s : State) :
    scope base (view (scope base s) s) = scope base s := rfl

theorem coeffs_view (sc : BorrowScope) (s : State) (p : Address) :
    Crypto.BlsFp2Mul.coeffs (view sc s).mem p = Crypto.BlsFp2Mul.coeffs s.mem p :=
  view_read_coefficients sc s.mem p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem program_extent (base : Address) (i : Image) :
    (imageAt base i).base = (codeArea base i).base ∧
      (imageAt base i).code.length = (codeArea base i).bytes := by
  cases i
  · exact ⟨rfl, rfl⟩
  · exact ⟨nested_product_address base |>.symm, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

noncomputable def clipped {base : Address} (c : Invocation base) : Invocation base :=
  { c with
    cpu := view (scope base c.cpu) c.cpu
    loaded := fun i => code_view (c.loaded i) (fun j fits => by
      rw [(program_extent base i).1]
      exact .inl (.inl ⟨i, caller_region_contains_offset _ (c.validCode i) j
        (by simpa only [(program_extent base i).2] using fits)⟩))
    readInput := fun p held => restrict_byte_read (.inl (.inr (.inr held))) (c.readInput p held)
    readOutput := fun p held => restrict_byte_read (.inr (.inl held)) (c.readOutput p held)
    writeOutput := fun p held => restrict_byte_write (.inl held) (c.writeOutput p held)
    readStack := fun p held => restrict_byte_read (.inr (.inr held)) (c.readStack p held)
    writeStack := fun p held => restrict_byte_write (.inr held) (c.writeStack p held)
    readConstants := fun p held => restrict_byte_read (.inl (.inr (.inl held))) (c.readConstants p held)
    canonical := by rw [view_layout, coeffs_view]; exact c.canonical
    exponentValue := by simpa only [Crypto.BlsFp12Mul.ARM64.view_mem, readWords, restricted_read64] using c.exponentValue
    oneValue := by simpa only [Crypto.BlsFp12Mul.ARM64.view_mem, readWords, restricted_read64] using c.oneValue
    modulusValue := by simpa only [Crypto.BlsFp12Mul.ARM64.view_mem, readWords, restricted_read64] using c.modulusValue
    addConstantsValue := by simpa only [Crypto.BlsFp12Mul.ARM64.view_mem, readWords, restricted_read64] using c.addConstantsValue
    negateConstantsValue := by simpa only [Crypto.BlsFp12Mul.ARM64.view_mem, readWords, restricted_read64] using c.negateConstantsValue
    inverseValue := by simpa only [Crypto.BlsFp12Mul.ARM64.view_mem, restricted_read64] using c.inverseValue }

end Crypto.BlsFp2Inverse.ARM64
