import Proofs.SHA512OneShot.ARM64CallerFinalFrame

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (firstPadBlock lastPadBlock)
open Crypto.SHA512Block.ARM64 (SeedRoutine SeedFrameReturn SeedFrameRestored seedFrame_leave seedFrame_enter
  finalSaved emitDigest_effect digestInitialize)
open Crypto.ARM64.Imported (runDecoded caller_region_contains_offset caller_outside_delta address_delta)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_canRead writeWords_word read64_eq_of_cells savedRegister)

theorem callerDigest_keepsRead {base : Word} (call : Invocation base) (p : Word) (n : Nat)
    (before : call.view.mem.canRead p n = true) : call.digestDone.mem.canRead p n = true := by
  obtain ⟨_, path⟩ := callerLastPath call
  have result := emitDigest_effect (digestStart call.preparedLength) (callerDigestInput call).output 8 (by decide)
  have same (s : Arm64.State) : (runDecoded digestInitialize s).mem = s.mem := rfl
  rw [show call.digestDone.mem = _ from result.memory]
  apply writeWords_canRead
  rw [show (digestStart call.preparedLength).mem = _ from same (returnLastBlock call.preparedLength)]
  exact path.keepsReadable p n (lastEntry_keepsRead call p n before)

private theorem priorOffset (root : Word) (lower start : Nat) (h : lower < start) (fit : start ≤ 1040) :
    128 ≤ (root + BitVec.ofNat 64 lower - (root + BitVec.ofNat 64 start)).toNat := by
  rw [← BitVec.sub_sub, BitVec.add_comm root, BitVec.add_sub_cancel, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start < 2^64), Nat.mod_eq_of_lt (by omega : lower < 2^64),
    Nat.mod_eq_of_lt (by omega : 2^64 - start + lower < 2^64)]
  omega

def Invocation.finalized {base : Word} (call : Invocation base) :=
  runDecoded SeedRoutine.finalize.restore (zeroStatus call.digestDone)

set_option maxRecDepth 8192 in
theorem callerFinalReturnFrame {base : Word} (call : Invocation base) :
    SeedFrameReturn .finalize (callerFinalizeEntry call.view call.message) call.digestDone := by
  let s := call.view
  let root := call.memory.frame.base
  let entry := callerFinalizeEntry s call.message
  let saved := finalSaved entry
  let start := callerFinalizeStarted s call.message
  have site := callerFinalizeSite call
  have final := finalBody_result start (BitVec.ofNat 64 call.message.bytes.size) (firstPadBlock call.message.bytes.data)
    (lastPadBlock call.message.bytes.data) ⟨callerPadInput call, callerPrepareLength call, callerDigestInput call⟩
  have framed := seedFrame_enter .finalize entry site.frame
  have prep := Crypto.SHA512Block.ARM64.finalArgs_effect saved
  have afterSave : start.mem = frameMem entry 96#64 := prep.memory.trans framed.memory
  have rootAddr : entry.sp - 96#64 = root + BitVec.ofNat 64 640 := by
    rw [show entry.sp = _ from site.entryStack, BitVec.sub_sub]
    change s.sp - 400#64 = s.sp - 1040#64 + 640#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  have ctx : s.sp - 304#64 = root + BitVec.ofNat 64 736 := by
    change s.sp - 304#64 = s.sp - 1040#64 + 736#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
  refine ⟨site.frame.bottom, ?_, ?_, ?_, (callerDigest_running call).trans site.entryLive.symm⟩
  · rw [show call.digestDone.sp = _ from final.stack, site.stack, site.entryStack,
      SeedRoutine.locals, BitVec.sub_zero, BitVec.sub_sub]
    rfl
  · intro i
    rw [rootAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact callerDigest_keepsRead call _ _ (call.spanRead _ call.caller.memory.frameValid
      (fun _ h => .inr (.inr (.inl h))) _ 8 (by change 640 + 8 * i.val + 8 ≤ 1040; have := i.isLt; omega))
  · intro i
    rw [← writeWords_word entry.mem (entry.sp - 96#64) (fun k => entry.readReg64 (savedRegister k))
      12 i.val i.isLt (by decide)]
    change call.digestDone.mem.read64 _ = (frameMem entry 96#64).read64 _
    rw [← afterSave]
    apply read64_eq_of_cells
    intro j
    let p := entry.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    let off := 640 + (8 * i.val + j.val)
    have location : p = root + BitVec.ofNat 64 off := by
      unfold p off
      rw [rootAddr, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have inside : off < 736 := by unfold off; have := i.isLt; have := j.isLt; omega
    have work : 640 ≤ (p - root).toNat := by
      rw [location, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      unfold off
      omega
    have hash : 64 ≤ (p - (s.sp - 304#64)).toNat := by
      rw [ctx, location]
      exact (by decide : 64 ≤ 128).trans (priorOffset _ _ _ inside (by decide))
    have buffer : 128 ≤ (p - (s.sp - 304#64 + 72#64)).toNat := by
      rw [ctx, BitVec.add_assoc, location]
      exact priorOffset _ off 808 (by omega) (by decide)
    have digest : 64 ≤ (p - s.readReg64 .x1).toNat := by
      apply caller_outside_delta call.memory.digest call.caller.memory.digestValid
      intro hit
      apply call.caller.memory.digestFrame p ⟨hit, ?_⟩
      rw [location]
      exact caller_region_contains_offset _ call.caller.memory.frameValid _ (by change off < 1040; omega)
    exact (callerDigest_frame call p work hash buffer digest).cell

theorem callerFinalReturn {base : Word} (call : Invocation base) :
    SeedFrameRestored (callerFinalizeEntry call.view call.message) call.digestDone call.finalized :=
  by
    have retired := seedFrame_leave .finalize _ _ (SeedFrameReturn.zeroStatus (callerFinalReturnFrame call))
    exact ⟨retired.memory.trans (zeroStatus_memory _), retired.stack, retired.returns, retired.status, retired.registers⟩

end Crypto.SHA512OneShot.ARM64
