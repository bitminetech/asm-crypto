import Proofs.BlsG2MulNegX.RISCVResources
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2MulNegX.RISCV64
open Crypto.BlsG2Add.RISCV64 (ReadWindow WriteWindow)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restrictMem restricted_scope restricted_read
  restricted_write restricted_read8 restricted_read64 restricted_exec restore_replay)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)

open Crypto.BlsG2Mul.Standard.RISCV64 (clipped_loaded restrict_suffix)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)

noncomputable def clip {base : Addr} (c : Resources base) : Invocation base := by
  let v := view (scopeAt c.cpu) c.cpu
  refine { c with
    cpu := v
    permissions := restricted_scope _ _
    placed := ?_
    padding := ⟨restrict_suffix c.padding.main,restrict_suffix c.padding.mul.main,
      restrict_suffix c.padding.mul.addition,restrict_suffix c.padding.mul.doubling⟩
    literal := by
      intro i
      change (restrictMem (scopeAt c.cpu) c.cpu.mem).read8 _ = _
      rw [restricted_read8]
      exact c.literal i
    reads := fun i p h => restrict_byte_read (.inl (.inr ⟨i,h⟩)) (c.reads i p h)
    readDest := fun i p h => restrict_byte_read (.inr ⟨i,h⟩) (c.readDest i p h)
    writes := fun i p h => restrict_byte_write ⟨i,h⟩ (c.writes i p h)
    oneMatches := by simpa only [v,readWords,view_mem,restricted_read64] using c.oneMatches
    negModulus := by simpa only [v,BlsFpNeg.RISCV64.Standard.memoryWords,view_mem,restricted_read64] using c.negModulus
    parameterMatches := by simpa only [v,Crypto.P256.ModAdd.RISCV64.readLimbs,view_mem,restricted_read64] using c.parameterMatches
    canonical := ?_
    modulusMatches := ?_
    arithmeticModulus := ?_
    inverseMatches := ?_ }
  · refine ⟨clipped_loaded _ _ _ c.placed.loaded,?_,c.placed.even⟩
    intro id
    change v.mem.canExec (extent c.cpu id).base (extent c.cpu id).bytes = true
    rw [view_mem, restricted_exec (n := (extent c.cpu id).bytes) (scope := scopeAt c.cpu)
      (m := c.cpu.mem) (fun i hi => .inl (.inl ⟨id, caller_region_contains_offset _ (c.codeValid id) i hi⟩))]
    exact c.placed.exec id
  · intro i
    simpa only [v,readFp2,readWords,view_mem,restricted_read64] using c.canonical i
  · intro op
    simpa only [v, readWords, view_mem, restricted_read64] using c.arithmeticModulus op
  · simpa only [v, readWords, view_mem, restricted_read64] using c.modulusMatches
  · simpa only [v, view_mem, restricted_read64] using c.inverseMatches

theorem linked_at_view (sc : BorrowScope) (s : CPU) : linkedAt (view sc s) = linkedAt s := by
  unfold linkedAt
  congr 1

#print axioms clip
#print axioms linked_at_view
end Crypto.BlsG2MulNegX.RISCV64
