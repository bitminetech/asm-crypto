import Proofs.SHA512OneShot.ARM64CallerFinalReturn
import Proofs.SHA512Block.ARM64SeedWrapperDescriptor

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.ARM64.Imported (address_delta write64_cells_outside caller_region_contains_offset caller_outside_delta runDecoded)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside frameMem savedRegister)
open Crypto.SHA512Block.ARM64

private theorem slotDistance (sp : Word) (off : Nat) (h : off < 96) (back : Nat)
    (away : 96 ≤ back) (fit : back ≤ 1040) :
    (sp - 96#64 + BitVec.ofNat 64 off - (sp - BitVec.ofNat 64 back)).toNat = back - 96 + off := by
  have adjust : sp - 96#64 + BitVec.ofNat 64 off =
      sp - BitVec.ofNat 64 back + BitVec.ofNat 64 (back - 96 + off) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 1
    have sum : BitVec.ofNat 64 back = 96#64 + BitVec.ofNat 64 (back - 96) := by
      rw [← show BitVec.ofNat 64 96 = 96#64 from rfl, ← BitVec.ofNat_add]
      congr 1
      omega
    rw [sum, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [adjust, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem wrapperSavedCell {base : Word} (call : Invocation base) (off : Nat) (within : off < 96) :
    call.finalized.mem.cells (call.view.sp - 96#64 + BitVec.ofNat 64 off) =
      (frameMem call.view 96#64).cells (call.view.sp - 96#64 + BitVec.ofNat 64 off) := by
  let s := call.view
  let p := s.sp - 96#64 + BitVec.ofNat 64 off
  let q := callerFinalizeStarted s call.message
  let f := call.blockFront
  let up := wrapperUpdateEntry s
  let opened := updateSaved up
  have away (back width : Nat) (h : 96 ≤ back) (cap : back ≤ 1040) (low : width ≤ back - 96) :
      width ≤ (p - (s.sp - BitVec.ofNat 64 back)).toNat := by
    rw [slotDistance _ _ within _ h cap]
    omega
  have init := callerInitStages call
  have frame := seedFrame_enter .wrapper s init.frame
  have initialCell := wrapperPrefix_afterSave s init.frame init.operands p (away 304 72 (by decide) (by decide) (by decide))
  have saveUpdate := seedFrame_enter .update up (callerUpdateFront call).frame
  have upSP : up.sp - 96#64 = s.sp - 400#64 := by
    rw [show up.sp = _ from (callerUpdateStage call).stack, BitVec.sub_sub]
    rfl
  have savedUpdate : opened.mem.cells p = up.mem.cells p := by
    rw [show opened.mem = _ from saveUpdate.memory, frameMem, upSP]
    exact writeWords_outside _ _ _ 12 _ (away 400 96 (by decide) (by decide) (by decide))
  have front := callerUpdateFront call
  have lo := callerBlockSite call
  have after := updateFront_effect opened _ front.ready
  have countPos : s.sp - 304#64 + 64#64 = s.sp - 240#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have bufferPos : s.sp - 304#64 + 72#64 = s.sp - 232#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have countKept : f.mem.cells p = opened.mem.cells p := by
    rw [show f.mem = _ from after.memory, front.context, countPos]
    exact write64_cells_outside _ _ _ _ (away 240 8 (by decide) (by decide) (by decide))
  have buf : 128 ≤ (p - (s.sp - 304#64 + 72#64)).toNat := by
    rw [bufferPos]
    exact away 232 128 (by decide) (by decide) (by decide)
  have blockStack : f.sp - 640#64 = s.sp - 1040#64 := by
    rw [show f.sp = _ from lo.stack, BitVec.sub_sub]
    rfl
  have data := updateBody_result f (messageBlocks call.message.bytes.data) (callerUpdateData call)
  have bodyKeeps : (callerUpdateBody s call.message).mem.cells p = f.mem.cells p :=
    data.outside p (fun _ => by rw [blockStack]; exact away 1040 640 (by decide) (by decide) (by decide))
      (by rw [show f.readReg64 .x19 = _ from lo.context]; exact away 304 64 (by decide) (by decide) (by decide))
      (by rw [show f.readReg64 .x19 = _ from lo.context]; exact (Nat.le_of_lt (Nat.mod_lt (f.readReg64 .x21).toNat (by decide : 0 < 128))).trans buf)
  have finalSP : (callerFinalizeEntry s call.message).sp - 96#64 = s.sp - 400#64 := by
    rw [show (callerFinalizeEntry s call.message).sp = _ from (callerFinalizeSite call).entryStack, BitVec.sub_sub]
    rfl
  have finalSave := finalStarted_keepsCell call p (by rw [finalSP]; exact away 400 96 (by decide) (by decide) (by decide))
  have resultOutside : 64 ≤ (p - s.readReg64 .x1).toNat := by
    apply caller_outside_delta call.memory.digest call.caller.memory.digestValid
    intro hit
    apply call.caller.memory.digestFrame p ⟨hit, ?_⟩
    have loc : p = call.memory.frame.base + BitVec.ofNat 64 (944 + off) := by
      unfold p
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      congr 1
      change s.sp - 96#64 = s.sp - 1040#64 + 944#64
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [loc]
    exact caller_region_contains_offset _ call.caller.memory.frameValid _ (by change 944 + off < 1040; omega)
  have digest := callerDigest_frame call p (away 1040 640 (by decide) (by decide) (by decide))
    (away 304 64 (by decide) (by decide) (by decide)) buf resultOutside
  have previous := (callerFinalReturn call).memory
  exact (congrArg (fun m : Arm64.Memory => m.cells p) previous).trans
    (digest.cell.trans (finalSave.trans (bodyKeeps.trans (countKept.trans (savedUpdate.trans (initialCell.2.trans
      (congrArg (fun m : Arm64.Memory => m.cells p) frame.memory)))))))

private theorem wrapperSlot {base : Word} (call : Invocation base) (i : Fin 12) :
    call.finalized.mem.read64 (call.view.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
      call.view.readReg64 (savedRegister i.val) := by
  rw [← writeWords_word call.view.mem (call.view.sp - 96#64) (fun k => call.view.readReg64 (savedRegister k))
    12 i.val i.isLt (by decide)]
  change call.finalized.mem.read64 _ = (frameMem call.view 96#64).read64 _
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact wrapperSavedCell call _ (by have := i.isLt; have := j.isLt; omega)

theorem callerWrapperFrame {base : Word} (call : Invocation base) :
    SeedFrameReturn .wrapper call.view call.finalized := by
  have result := callerFinalReturn call
  have entry := callerFinalizeSite call
  refine ⟨(wrapperFrame_fromCaller call).bottom, ?_, ?_, wrapperSlot call,
    result.status.trans (entry.entryLive.trans call.caller.running.symm)⟩
  · rw [result.stack, entry.entryStack, SeedRoutine.locals, BitVec.sub_sub]
    rfl
  · intro i
    rw [result.memory]
    apply callerDigest_keepsRead call
    have address : call.view.sp - 96#64 = call.memory.frame.base + BitVec.ofNat 64 944 := by
      change call.view.sp - 96#64 = call.view.sp - 1040#64 + 944#64
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact call.spanRead _ call.caller.memory.frameValid (fun _ h => .inr (.inr (.inl h))) _ 8
      (by change 944 + 8 * i.val + 8 ≤ 1040; have := i.isLt; omega)

def Invocation.returned {base : Word} (call : Invocation base) :=
  runDecoded SeedRoutine.wrapper.restore (zeroStatus call.finalized)

theorem callerWrapperReturn {base : Word} (call : Invocation base) :
    SeedFrameRestored call.view call.finalized call.returned := by
  have body := seedFrame_leave .wrapper _ _ (SeedFrameReturn.zeroStatus (callerWrapperFrame call))
  exact ⟨body.memory.trans (zeroStatus_memory _), body.stack, body.returns, body.status, body.registers⟩

end Crypto.SHA512OneShot.ARM64
