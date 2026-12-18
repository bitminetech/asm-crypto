import Proofs.BlsMiller.ARMShift
import Proofs.BlsMiller.ARMLength
import Proofs.BlsMiller.Original
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.ARM64.ImportedScheduledGuarantees

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2000000
namespace Crypto.BlsMiller.ARM64

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset SameCellsOn)
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointValue pointRegion)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFp12Mul.ARM64 (view view_mem readWords_view code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Arm64 (State)

theorem image_extent (k : Bool) (base : Word) (i : Image k) :
    (program k base i).base = (extent k base i).base ∧
    (program k base i).code.length = (extent k base i).bytes := by
  obtain ⟨address,image,region⟩ := image_shift k base i
  refine ⟨address,?_⟩
  rw [image,region]
  exact image_length k i

theorem Context.clip {k : Bool} {base : Word} {l : Layout} {own : Nat} {s : State}
    (c : Context k base l own s) :
    Context k base l own (view (scopeAt k base l own) s) := by
  refine { c with
    code := ?_
    memory := ⟨c.memory.space,?_,fun p h => restrict_byte_write h (c.memory.writes p h)⟩
    readPool := fun p h => restrict_byte_read (.inl (.inr (.inl h))) (c.readPool p h)
    readSquared := fun p h => restrict_byte_read (.inl (.inr (.inr (.inl h)))) (c.readSquared p h)
    readSquare := fun op p h =>
      restrict_byte_read (.inl (.inr (.inr (.inr (.inl ⟨op,h⟩))))) (c.readSquare op p h)
    readNeg := fun p h =>
      restrict_byte_read (.inl (.inr (.inr (.inr (.inr (.inl h)))))) (c.readNeg p h)
    readOne := fun a p h =>
      restrict_byte_read (.inl (.inr (.inr (.inr (.inr (.inr (.inl ⟨a,h⟩))))))) (c.readOne a p h)
    modulus := by simpa only [view_mem, readWords, restricted_read64] using c.modulus
    inverse := by simpa only [view_mem, restricted_read64] using c.inverse
    squared := by simpa only [view_mem, readWords_view] using c.squared
    squareModulus := by simpa only [view_mem, readWords, restricted_read64] using c.squareModulus
    squareInverse := by simpa only [view_mem, restricted_read64] using c.squareInverse
    neg := by simpa only [view_mem, readWords, restricted_read64] using c.neg
    one := fun h => ⟨(c.one h).valid,(c.one h).fixed,by
      simpa only [view_mem, readWords, restricted_read64] using (c.one h).value⟩ }
  · intro i
    apply code_view (c.code i)
    intro j hj
    refine .inl (.inl ⟨i, ?_⟩)
    change (extent k base i).Contains ((program k base i).base + BitVec.ofNat 64 j)
    rw [(image_extent k base i).1]
    exact caller_region_contains_offset _ (c.bounds.codeValid i) j ((image_extent k base i).2 ▸ hj)
  · intro p h
    apply restrict_byte_read _ (c.memory.reads p h)
    rcases h with ext | state | stack
    · exact .inl (.inr (.inr (.inr (.inr (.inr (.inr ext))))))
    · exact .inr (.inl state)
    · exact .inr (.inr (.inr stack))

theorem view_original (sc : BorrowScope) (s : State) (l : Layout) :
    Original l s.mem (view sc s).mem := by
  constructor <;> simp only [view_mem,BlsG2Double.readPoint,readQ,readFp2,readWords,restricted_read64,implies_true]

theorem view_value (scope : BorrowScope) (s : State) (p : Word) :
    pointValue (view scope s).mem p = pointValue s.mem p := by
  simp only [pointValue,readFp2,readWords,view_mem,restricted_read64]

theorem output_agrees {scope : BorrowScope} {p : Word} {s t : Arm64.Memory}
    (holds : SameCellsOn scope.protected s t) (valid : (pointRegion p).Valid)
    (held : ∀ addr, (pointRegion p).Contains addr → scope.protected addr) :
    pointValue t p = pointValue s p := by
  have read (i : Fin 3) :
      (readFp2 t (p + BitVec.ofNat 64 ((96 : Nat) * (i : Nat)))).values =
      (readFp2 s (p + BitVec.ofNat 64 ((96 : Nat) * (i : Nat)))).values := by
    have fit : (96 : Nat) * (i : Nat)+96 ≤ (pointRegion p).bytes := by change _ ≤ 288; have := i.isLt; omega
    have pair := slice_valid _ _ _ valid fit (by decide : 0 < 96)
    apply congrArg Crypto.BlsFp2Add.Coefficients.values
    apply fp2_bytes_agree _ _ pair
    intro addr hit
    exact (holds addr (held addr (slice_inside _ _ _ valid fit (by decide) _ hit))).symm
  have zero := read 0
  change (readFp2 t (p + 0#64)).values = (readFp2 s (p + 0#64)).values at zero
  rw [BitVec.add_zero] at zero
  exact Prod.ext zero (Prod.ext (read 1) (read 2))

#print axioms image_extent
#print axioms Context.clip
#print axioms view_original
#print axioms view_value
#print axioms output_agrees

end Crypto.BlsMiller.ARM64
