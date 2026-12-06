import Proofs.SHA512OneShot.ARM64CallerUpdateData
import Proofs.Ed25519PublicKey.ARM64LinkedScheduling

namespace Crypto.SHA512OneShot.ARM64

open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Block (Word)
open Crypto.Reference.SHA512Digest (messageBlocks)
open Crypto.SHA512Block.ARM64 (wrapperUpdateEntry updateFrontDone updateSaved SeedRoutine SeedFrameReturn seedFrame_enter seedFrame_leave
  SeedFrameRestored seedCopyTest seedCopyTest_effect seedStatusZero)
open Crypto.ARM64.Imported (runDecoded address_delta write64_cells_outside canRead_write64)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedReplay)
open Crypto.HMACSHA256.ARM64 (savedRegister frameMem writeWords_word read64_eq_of_cells)

def callerUpdateBody (s : Arm64.State) (m : ByteList) :=
  updateBody (updateFrontDone (wrapperUpdateEntry s)) (messageBlocks m.bytes.data)

def zeroStatus (s : Arm64.State) := runDecoded seedStatusZero s

theorem zeroStatus_memory (s : Arm64.State) : (zeroStatus s).mem = s.mem := rfl
theorem zeroStatus_stack (s : Arm64.State) : (zeroStatus s).sp = s.sp := rfl
theorem zeroStatus_running (s : Arm64.State) : (zeroStatus s).status = s.status := rfl
theorem zeroStatus_cursor (s : Arm64.State) : (zeroStatus s).pc = s.pc + 4#64 := rfl

theorem SeedFrameReturn.zeroStatus {f : SeedRoutine} {s t : Arm64.State} (ready : SeedFrameReturn f s t) :
    SeedFrameReturn f s (zeroStatus t) :=
  ⟨ready.aligned, (zeroStatus_stack t).trans ready.stack,
    fun i => by rw [zeroStatus_memory]; exact ready.read i,
    fun i => by rw [zeroStatus_memory]; exact ready.words i,
    (zeroStatus_running t).trans ready.status⟩

def callerUpdated (s : Arm64.State) (m : ByteList) := runDecoded SeedRoutine.update.restore (zeroStatus (callerUpdateBody s m))

private theorem linkedDone {s t : Arm64.State} {events} (path : LinkedReplay s events t) : t.status = .Running := by
  induction path with
  | nil _ run => exact run
  | step _ _ _ _ _ done => exact done

private theorem callerTailRunning {base : Word} (call : Invocation base) :
    (updateTailEntry (messageBlocks call.message.bytes.data) call.blockFront).status = .Running := by
  let f := call.blockFront
  let blocks := messageBlocks call.message.bytes.data
  have after := tailArguments_effect (updateAfterBlocks blocks f)
  rw [show (updateTailEntry blocks f).status = _ from after.status]
  by_cases empty : blocks = []
  · rw [updateAfterBlocks, if_pos (List.isEmpty_iff.mpr empty)]
    exact (updateBlockGate_effect f).status.trans (callerBlockSite call).live
  · rw [updateAfterBlocks, if_neg (by simpa [List.isEmpty_iff] using empty)]
    obtain ⟨_, native⟩ := callerUpdateCompressorPath call empty
    exact linkedDone native

private theorem belowFrame (root : Word) (offset boundary span : Nat)
    (apart : offset < boundary) (small : boundary ≤ 1040) (width : span ≤ 128) :
    span ≤ (root + BitVec.ofNat 64 offset - (root + BitVec.ofNat 64 boundary)).toNat := by
  rw [← BitVec.sub_sub, BitVec.add_comm root, BitVec.add_sub_cancel, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : boundary < 2^64),
    Nat.mod_eq_of_lt (by omega : offset < 2^64), Nat.mod_eq_of_lt (by omega : 2^64 - boundary + offset < 2^64)]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem callerUpdateReturnFrame {base : Word} (call : Invocation base) :
    SeedFrameReturn .update (wrapperUpdateEntry call.view) (callerUpdateBody call.view call.message) := by
  let f := call.blockFront
  let blocks := messageBlocks call.message.bytes.data
  let next := updateTailEntry blocks f
  let tail := (f.readReg64 .x21).toNat % 128
  let body := callerUpdateBody call.view call.message
  let opened := updateSaved (wrapperUpdateEntry call.view)
  let entry := wrapperUpdateEntry call.view
  let root := call.memory.frame.base
  have native := callerBlockSite call
  have ready := callerUpdateData call
  have original := callerUpdateFront call
  have stage := callerUpdateStage call
  have reduced := updateBody_result f blocks ready
  have copied := copyPrefix_effect next tail (updateCopyGrants f blocks ready) tail (by omega)
  obtain ⟨_, startPath⟩ := original.path
  have mid := updateFront_effect opened _ original.ready
  have work : f.sp - 640#64 = root := by rw [show f.sp = _ from native.stack, BitVec.sub_sub]; rfl
  have context : f.readReg64 .x19 = root + BitVec.ofNat 64 736 := by
    rw [show f.readReg64 .x19 = _ from native.context]
    change call.view.sp - 304#64 = call.view.sp - 1040#64 + 736#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have buffer : f.readReg64 .x19 + 72#64 = root + BitVec.ofNat 64 808 := by rw [context, BitVec.add_assoc]; rfl
  have saved : entry.sp - 96#64 = root + BitVec.ofNat 64 640 := by
    rw [show entry.sp = _ from stage.stack, BitVec.sub_sub]
    change call.view.sp - 400#64 = call.view.sp - 1040#64 + 640#64
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have originalCell (p : Word) (off : Nat) (pos : p = root + BitVec.ofNat 64 off)
      (above : 640 ≤ off) (below : off < 736) : body.mem.cells p = opened.mem.cells p := by
    have out : body.mem.cells p = f.mem.cells p := by
      apply reduced.outside p
      · intro _
        rw [work, pos, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64)]
        exact above
      · rw [context, pos]
        exact belowFrame root off 736 64 below (by decide) (by decide)
      · rw [buffer, pos]
        exact belowFrame root off 808 tail (by omega) (by decide) (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
    rw [out, show f.mem = _ from mid.memory]
    apply write64_cells_outside
    have dest : opened.readReg64 .x0 + 64#64 = root + BitVec.ofNat 64 800 := by
      rw [original.context]
      change call.view.sp - 304#64 + 64#64 = call.view.sp - 1040#64 + 800#64
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [dest, pos]
    exact belowFrame root off 800 8 (by omega) (by decide) (by decide)
  have active : body.status = .Running :=
    (seedCopyTest_effect (copyPrefix next tail)).status.trans (copied.status.trans (callerTailRunning call))
  refine ⟨original.frame.bottom, ?_, ?_, ?_, active.trans stage.running.symm⟩
  · rw [show body.sp = _ from reduced.stack, show f.sp = _ from native.stack,
      show entry.sp = _ from stage.stack, SeedRoutine.locals, BitVec.sub_zero, BitVec.sub_sub]
    rfl
  · intro i
    have p : entry.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) = root + BitVec.ofNat 64 (640 + 8 * i.val) := by
      rw [saved, BitVec.add_assoc, ← BitVec.ofNat_add]
    have fit : 640 + 8 * i.val + 8 ≤ 1040 := by have := i.isLt; omega
    have pre := startPath.keepsReadable _ _ (call.spanRead _ call.caller.memory.frameValid
      (fun _ h => .inr (.inr (.inl h))) _ 8 fit)
    have readable : f.mem.canRead (entry.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      rw [p, show f.mem = _ from mid.memory]
      exact canRead_write64 _ _ _ _ _ pre
    have actual := callerTail_keepsReadable call _ _ readable
    rw [show (callerUpdateBody call.view call.message).mem = (copyPrefix next tail).mem from
      (seedCopyTest_effect (copyPrefix next tail)).memory]
    exact copied.read _ _ actual
  · intro i
    have word : opened.mem.read64 (entry.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        entry.readReg64 (savedRegister i.val) := by
      rw [show opened.mem = _ from (seedFrame_enter .update entry original.frame).memory]
      exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)
    refine Eq.trans ?_ word
    apply read64_eq_of_cells
    intro j
    have loc : entry.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val =
        root + BitVec.ofNat 64 (640 + (8 * i.val + j.val)) := by
      rw [saved, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    exact originalCell _ _ loc (by omega) (by have := i.isLt; have := j.isLt; omega)

theorem callerUpdateReturn {base : Word} (call : Invocation base) :
    SeedFrameRestored (wrapperUpdateEntry call.view) (callerUpdateBody call.view call.message)
      (callerUpdated call.view call.message) :=
  by
    have retired := seedFrame_leave .update _ _ (SeedFrameReturn.zeroStatus (callerUpdateReturnFrame call))
    exact ⟨retired.memory.trans (zeroStatus_memory _), retired.stack, retired.returns, retired.status, retired.registers⟩

end Crypto.SHA512OneShot.ARM64
