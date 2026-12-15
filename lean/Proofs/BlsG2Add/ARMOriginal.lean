import Proofs.BlsG2Add.ARMResources
import Proofs.HMACSHA256.BorrowedNative
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.KzgFrPow.ARMFPCR

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

namespace Crypto.BlsG2Add.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointValue pointRegion readPoint)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg view_sp view_scoped restore_linked_path readWords_view
  code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)

def imageAt (base : Word) (i : Image) := i.program base

theorem layout_view (sc : BorrowScope) (s : Arm64.State) :
    layout (view sc s) = layout s := by simp only [layout, view_reg, view_sp]

theorem scope_view (base : Word) (sc : BorrowScope) (s : Arm64.State) :
    scopeAt base (view sc s) = scopeAt base s := by simp only [scopeAt, layout_view, stackRegion, view_sp]

private theorem image_extent (base : Word) (i : Image) :
    (imageAt base i).base = (imageRegion base i).base ∧
    (imageAt base i).code.length = (imageRegion base i).bytes := by
  cases i with
  | wrapper => exact ⟨rfl, rfl⟩
  | child j => cases j <;> exact ⟨rfl, rfl⟩

noncomputable def clipped {base : Word} (c : Resources base) : Invocation base := by
  let sc := scopeAt base c.cpu
  refine { c with
    cpu := view sc c.cpu
    code := ?_
    disjoint := by simpa only [layout_view] using c.disjoint
    stackSource := by simpa only [layout_view] using c.stackSource
    stackOutput := by simpa only [layout_view] using c.stackOutput
    outPool := by simpa only [layout_view] using c.outPool
    outSquarePool := by simpa only [layout_view] using c.outSquarePool
    outSquared := by simpa only [layout_view] using c.outSquared
    outCode := by simpa only [layout_view] using c.outCode
    readSource := fun side p h =>
      restrict_byte_read (.inl (.inr (.inr (.inr (.inr (.inr ⟨side,h⟩)))))) (c.readSource side p h)
    readOne := fun p h => restrict_byte_read (.inl (.inr (.inr (.inr (.inl h))))) (c.readOne p h)
    oneMatches := by simpa only [view_mem, readWords, restricted_read64] using c.oneMatches
    writeOutput := fun p h => restrict_byte_write (.inl h) (c.writeOutput p h)
    readStack := fun p h => restrict_byte_read (.inr (.inr h)) (c.readStack p h)
    writeStack := fun p h => restrict_byte_write (.inr h) (c.writeStack p h)
    readPool := fun p h => restrict_byte_read (.inl (.inr (.inl h))) (c.readPool p h)
    readSquared := fun p h => restrict_byte_read (.inl (.inr (.inr (.inl h)))) (c.readSquared p h)
    readSquarePool := fun op p h =>
      restrict_byte_read (.inl (.inr (.inr (.inr (.inr (.inl ⟨op,h⟩)))))) (c.readSquarePool op p h)
    canonical := by simpa only [inputValue, layout_view, readFp2, view_mem, readWords, restricted_read64] using c.canonical
    modulusMatches := by simpa only [view_mem, readWords, restricted_read64] using c.modulusMatches
    inverseMatches := by simpa only [view_mem, restricted_read64] using c.inverseMatches
    squaredMatches := by simpa only [view_mem, readWords_view] using c.squaredMatches
    squareModuli := by simpa only [view_mem, readWords, restricted_read64] using c.squareModuli
    squareInverse := by simpa only [view_mem, restricted_read64] using c.squareInverse
    permissions := ?_ }
  · intro i
    apply code_view (c.code i)
    intro j hj
    refine .inl (.inl ⟨i, ?_⟩)
    change (imageRegion base i).Contains ((imageAt base i).base + BitVec.ofNat 64 j)
    rw [(image_extent base i).1]
    exact caller_region_contains_offset _ (c.codeValid i) j ((image_extent base i).2 ▸ hj)
  · rw [scope_view]
    exact view_scoped sc c.cpu.mem

end Crypto.BlsG2Add.ARM64
