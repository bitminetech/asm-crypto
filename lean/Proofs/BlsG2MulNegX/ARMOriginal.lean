import Proofs.BlsG2Mul.ARMOriginal
import Proofs.BlsG2MulNegX.ARMResources
import Proofs.HMACSHA256.BorrowedNative
import Proofs.ARM64.ImportedScheduledGuarantees
import Proofs.BlsFp12Mul.ARMViewReplay
import Proofs.KzgFrPow.ARMFPCR

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

namespace Crypto.BlsG2MulNegX.ARM64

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

theorem scope_view (base : Word) (sc : BorrowScope) (s : Arm64.State) :
    scopeAt base (view sc s) = scopeAt base s := rfl

private theorem image_extent (base : Word) (i : Image) :
    (imageAt base i).base = (imageRegion base i).base ∧
    (imageAt base i).code.length = (imageRegion base i).bytes := by
  cases i with
  | wrapper => exact ⟨rfl,rfl⟩
  | neg r => cases r <;> exact ⟨rfl,rfl⟩
  | mul r => exact BlsG2Mul.ARM64.image_extent (mulBase base) r

noncomputable def clipped {base : Word} (c : Resources base) : Invocation base := by
  let sc := scopeAt base c.cpu
  refine { c with
    cpu := view sc c.cpu
    code := ?_
    reads := fun i p h => restrict_byte_read (.inl (.inr ⟨i,h⟩)) (c.reads i p h)
    readDest := fun i p h => restrict_byte_read (.inr ⟨i,h⟩) (c.readDest i p h)
    writes := fun i p h => restrict_byte_write ⟨i,h⟩ (c.writes i p h)
    parameterMatches := by simpa only [view_mem, Crypto.P256.ModAdd.ARM64.readLimbs, restricted_read64] using c.parameterMatches
    negModulus := by simpa only [view_mem, readWords, restricted_read64, source,view_reg,point] using c.negModulus
    oneMatches := by simpa only [view_mem, readWords, restricted_read64, source,view_reg,point] using c.oneMatches
    canonical := by simpa only [BlsG2Mul.Canonical, point, view_reg, readFp2, view_mem, readWords, restricted_read64] using c.canonical
    modulusMatches := by simpa only [view_mem, readWords, restricted_read64, source, point, view_reg] using c.modulusMatches
    inverseMatches := by simpa only [view_mem, restricted_read64, source, point, view_reg] using c.inverseMatches
    squaredMatches := by simpa only [view_mem, readWords_view, source, point, view_reg] using c.squaredMatches
    squareModuli := by simpa only [view_mem, readWords, restricted_read64, source, point, view_reg] using c.squareModuli
    squareInverse := by simpa only [view_mem, restricted_read64, source, point, view_reg] using c.squareInverse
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

end Crypto.BlsG2MulNegX.ARM64
