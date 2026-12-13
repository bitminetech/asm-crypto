import Proofs.BlsFp2SquareStandard.ARMInvocation
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.BlsFp2SquareStandard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Mul.ARM64 (view code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64 view_read_coefficients)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem view_layout (scope : BorrowScope) (s : Arm64.State) :
    layout (view scope s) = layout s := rfl

theorem view_scope (base : Word) (s : Arm64.State) :
    scopeAt base (view (scopeAt base s) s) = scopeAt base s := rfl

theorem coeffs_view (scope : BorrowScope) (s : Arm64.State) (p : Word) :
    Crypto.BlsFp2Mul.coeffs (view scope s).mem p = Crypto.BlsFp2Mul.coeffs s.mem p :=
  view_read_coefficients scope s.mem p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem program_extent (base : Word) (i : Image) :
    (i.program base).base = (imageRegion base i).base ∧
      (i.program base).code.length = (imageRegion base i).bytes := by
  cases i <;> exact ⟨rfl, rfl⟩

noncomputable def clipped {base : Word} (c : LocalInvocation base) : LocalInvocation base :=
  { c with
    cpu := view (scopeAt base c.cpu) c.cpu
    map := fun i => code_view (c.map i) (fun j fits => by
      rw [(program_extent base i).1]
      exact .inl (.inl ⟨i, caller_region_contains_offset _ (c.codesValid i) j
        (by simpa only [(program_extent base i).2] using fits)⟩))
    readInput := fun p held => restrict_byte_read (.inl (.inr (.inr held))) (c.readInput p held)
    writeOutput := fun p held => restrict_byte_write (.inl held) (c.writeOutput p held)
    readStack := fun p held => restrict_byte_read (.inr (.inr held)) (c.readStack p held)
    writeStack := fun p held => restrict_byte_write (.inr held) (c.writeStack p held)
    readPool := fun op p held => restrict_byte_read (.inl (.inr (.inl ⟨op, held⟩))) (c.readPool op p held)
    inputCanonical := by rw [view_layout, coeffs_view]; exact c.inputCanonical
    modulus := fun op => by simpa only [Crypto.BlsFp12Mul.ARM64.view_mem, readWords, restricted_read64] using c.modulus op
    inverse := by simpa only [Crypto.BlsFp12Mul.ARM64.view_mem, restricted_read64] using c.inverse }

end Crypto.BlsFp2SquareStandard.ARM64
