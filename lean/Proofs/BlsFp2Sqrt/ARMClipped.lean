import Proofs.BlsFp2Sqrt.ARMInvocation
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Mul.ARM64 (view code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64 view_read_coefficients)
open Crypto.BlsFpNeg.ARM64 (readWords)

open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp12Mul.ARM64 (view_mem)

theorem view_fp2 (sc : BorrowScope) (s : State) (p : Address) :
    readFp2 (view sc s).mem p = readFp2 s.mem p := by
  simp only [view_mem, readFp2, readWords, restricted_read64]

theorem view_input (sc : BorrowScope) (s : State) :
    inputValue (view sc s) = inputValue s := by
  change (readFp2 (view sc s).mem (inputArea s).base).bytes = _
  rw [view_fp2]; rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem program_extent (base : Address) (i : Image) :
    (imageAt base i).base = (codeArea base i).base ∧
      (imageAt base i).code.length = (codeArea base i).bytes := by
  cases i <;> exact ⟨rfl, rfl⟩

noncomputable def clipped {base : Address} (c : Invocation base) : Invocation base :=
  { c with
    cpu := view (scope base c.cpu) c.cpu
    loaded := fun i => code_view (c.loaded i) (fun j fits => by
      rw [(program_extent base i).1]
      exact .inl (.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) j
        (by simpa only [(program_extent base i).2] using fits)⟩))
    readInput := fun p h => restrict_byte_read (.inl (.inr (.inr ⟨h, fun w => c.outputInput p ⟨w, h⟩⟩))) (c.readInput p h)
    writeOutput := fun ok p h => restrict_byte_write (.inl h)
      (c.writeOutput (by simpa only [accepted, view_input] using ok) p h)
    readStack := fun p held => restrict_byte_read (.inr (.inr held)) (c.readStack p held)
    writeStack := fun p held => restrict_byte_write (.inr held) (c.writeStack p held)
    readConstants := fun p held => restrict_byte_read (.inl (.inr (.inl held))) (c.readConstants p held)
    inputCanonical := by
      change (readFp2 (view (scope base c.cpu) c.cpu).mem (inputArea c.cpu).base).canonical
      rw [view_fp2]; exact c.inputCanonical
    exponentValue := by simpa only [view_mem, readWords, restricted_read64] using c.exponentValue
    halfValue := by simpa only [view_mem, readWords, restricted_read64] using c.halfValue
    oneValue := by simpa only [view_mem, readWords, restricted_read64] using c.oneValue
    inverseExponentValue := by simpa only [view_mem, readWords, restricted_read64] using c.inverseExponentValue
    directModulus := by simpa only [view_mem, readWords, restricted_read64] using c.directModulus
    modulusValue := by simpa only [view_mem, readWords, restricted_read64] using c.modulusValue
    inverseValue := by simpa only [view_mem, restricted_read64] using c.inverseValue }

end Crypto.BlsFp2Sqrt.ARM64
