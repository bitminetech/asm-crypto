import Proofs.SHA512Blocks.ARM64OrdinaryDigest

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.Reference.SHA512Block (Word)
open Crypto.ARM64.Imported (runDecoded address_delta caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_canRead writeWords_word read64_eq_of_cells frameMem savedRegister)
open Crypto.SHA512Block.ARM64 (hashAddress emitDigest_effect SeedFrameReturn SeedRoutine seedFrame_enter finalSaved finalReturning finalArgs_effect serializedWord)
open Crypto.SHA512OneShot (encodedLength_outside)
open Crypto.SHA512OneShot.ARM64 (padBlock padBlock_result padBranch_effect clearIndex clearPrefix_effect)

private theorem oneBlockOutside (s : Arm64.State) (input : Subcall s 1#64) (p : Word)
    (work : 640 ≤ (p - (s.sp - 640#64)).toNat) (hash : 64 ≤ (p - hashAddress s).toNat) :
    (returned s 1).mem.cells p = s.mem.cells p := by
  have count : (1#64 : Word).toNat = 1 := rfl
  have same := input.result.outside p work hash
  exact (congrArg (fun n => (returned s n).mem.cells p) count).symm.trans same

private theorem savesBelowLength (p align : Word) (outside : 128 ≤ (p - align).toNat) :
    16 ≤ (p - (align + 112#64)).toNat := by
  rw [← BitVec.sub_sub]
  have gap : 112 ≤ (p - align).toNat := (by decide : 112 ≤ 128).trans outside
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact gap)]
  change 16 ≤ (p - align).toNat - 112
  omega

private theorem finalSelectedFrame {base : Word} (call : Invocation base) (p : Word)
    (outside : 128 ≤ (p - (call.view.sp - 304#64 + 72#64)).toNat) :
    call.finalSelected.mem.cells p = call.finalStart.mem.cells p := by
  let padded := padBlock call.finalStart (call.lengthWord.toNat % 128)
  have atPad := ordinaryPaddingSite call
  have built := padBlock_result call.finalStart call.lengthWord atPad.grants
  have memory : call.finalSelected.mem = padded.mem := (padBranch_effect padded call.lengthWord built.storedCount).memory
  exact (congrArg (fun m : Arm64.Memory => m.cells p) memory).trans
    (built.outside p (by simpa only [atPad.buffer] using outside))

set_option maxRecDepth 8192 in
private theorem lengthSiteFrame {base : Word} (call : Invocation base) (p : Word)
    (work : 640 ≤ (p - (call.view.sp - 400#64 - 640#64)).toNat)
    (chain : 64 ≤ (p - (call.view.sp - 304#64)).toNat)
    (pad : 128 ≤ (p - (call.view.sp - 304#64 + 72#64)).toNat) :
    call.lengthSite.mem.cells p = call.finalSelected.mem.cells p := by
  by_cases short : call.lengthWord.toNat % 128 < 112
  · exact congrArg (fun s : Arm64.State => s.mem.cells p) (show call.lengthSite = call.finalSelected from if_pos short)
  · have long := Nat.le_of_not_gt short
    let old := call.afterExtra
    let clear := runDecoded clearIndex old
    have extra := ordinaryFinalExtra call long
    have selected := ordinaryFinalSelection call
    have atJump := selected.pc.trans (congrArg ((base + 464#64) + ·) (if_neg short))
    have memory : call.extraEntryState.mem = call.finalSelected.mem := (extraEntry_effect call.finalSelected atJump).memory
    have workBefore : 640 ≤ (p - (call.extraEntryState.sp - 640#64)).toNat :=
      (congrArg (fun q : Word => 640 ≤ (p - (q - 640#64)).toNat) extra.inputs.stack).mpr work
    have hashBefore : 64 ≤ (p - hashAddress call.extraEntryState).toNat :=
      (congrArg (fun q : Word => 64 ≤ (p - q).toNat) extra.inputs.context).mpr chain
    have returnedState : old = returned call.extraEntryState 1 := by
      unfold old Invocation.afterExtra extraReturned Invocation.extraEntryState Invocation.finalSelected
      rfl
    have unchanged : old.mem.cells p = call.extraEntryState.mem.cells p :=
      (congrArg (fun v : Arm64.State => v.mem.cells p) returnedState).trans
        (oneBlockOutside call.extraEntryState extra.compression p workBefore hashBefore)
    have buffer : clear.readReg64 .x21 = call.view.sp - 304#64 + 72#64 := by
      have kept : clear.readReg64 .x21 = old.readReg64 .x21 := (indexEffects old).2.2
      exact kept.trans ((extra.compression.result.registers.regs 21 (by decide)).trans
        ((show call.extraEntryState.readReg64 .x21 = call.finalSelected.readReg64 .x21 from rfl).trans selected.buffer))
    have idx : clear.readReg64 .x10 = 0#64 := (indexEffects old).2.1
    have written := clearPrefix_effect clear idx (clearReady old extra.clear) 14 (by decide)
    have same : call.lengthSite = clearExtraBuffer old := if_neg short
    have preserved := writeWords_outside old.mem (call.view.sp - 304#64 + 72#64) (fun _ => 0#64) 14 p
      ((by decide : 8 * 14 ≤ 128).trans pad)
    have cleared : call.lengthSite.mem = writeWords old.mem (call.view.sp - 304#64 + 72#64) (fun _ => 0#64) 14 :=
      (congrArg Arm64.State.mem same).trans (written.memory.trans
        ((congrArg (fun m => writeWords m (clear.readReg64 .x21) (fun _ => 0#64) 14) (indexEffects old).1).trans
          (congrArg (fun q => writeWords old.mem q (fun _ => 0#64) 14) buffer)))
    exact (congrArg (fun m : Arm64.Memory => m.cells p) cleared).trans
      (preserved.trans (unchanged.trans (congrArg (fun m : Arm64.Memory => m.cells p) memory)))

set_option maxRecDepth 8192 in
theorem ordinaryFinal_frame {base : Word} (call : Invocation base) (p : Word)
    (work : 640 ≤ (p - (call.view.sp - 400#64 - 640#64)).toNat)
    (chain : 64 ≤ (p - (call.view.sp - 304#64)).toNat)
    (pad : 128 ≤ (p - (call.view.sp - 304#64 + 72#64)).toNat)
    (digest : 64 ≤ (p - call.view.readReg64 .x1).toNat) :
    (finalOutput call.finalEntryState call.lengthWord).mem.cells p = call.finalStart.mem.cells p := by
  have last := ordinaryLast call
  have loop := ordinaryDigestLoop call
  have len := ordinaryLengthSite call
  have workBefore : 640 ≤ (p - (call.lastCore.sp - 640#64)).toNat :=
    (congrArg (fun q : Word => 640 ≤ (p - (q - 640#64)).toNat) last.inputs.stack).mpr work
  have hashBefore : 64 ≤ (p - hashAddress call.lastCore).toNat :=
    (congrArg (fun q : Word => 64 ≤ (p - q).toNat) last.inputs.context).mpr chain
  have returnedState : shortReturned call.lastPad = returned call.lastCore 1 := by
    unfold shortReturned Invocation.lastCore
    rfl
  have kept : (shortReturned call.lastPad).mem.cells p = call.lastCore.mem.cells p :=
    (congrArg (fun v : Arm64.State => v.mem.cells p) returnedState).trans
      (oneBlockOutside call.lastCore last.compression p workBefore hashBefore)
  have reset (s : Arm64.State) : (runDecoded digestReset s).mem = s.mem := rfl
  have resetMem : call.digestLoop.mem = (shortReturned call.lastPad).mem := reset _
  have encoded := encodedLength_outside call.lengthSite.mem (call.lengthSite.readReg64 .x21 + 112#64)
    call.lengthWord p (by rw [len.buffer]; exact savesBelowLength p _ pad)
  have length := (congrArg (fun m : Arm64.Memory => m.cells p) (ordinaryLastMemory call)).trans encoded
  have store := emitDigest_effect call.digestLoop loop.grants 8 (by decide)
  have after := writeWords_outside call.digestLoop.mem (call.digestLoop.readReg64 .x20) (serializedWord call.digestLoop) 8 p
    (by simpa only [loop.output] using digest)
  exact (congrArg (fun m : Arm64.Memory => m.cells p) store.memory).trans
    (after.trans ((congrArg (fun m : Arm64.Memory => m.cells p) resetMem).trans
      (kept.trans (length.trans ((lengthSiteFrame call p work chain pad).trans (finalSelectedFrame call p pad))))))

private theorem earlierSlot (root : Word) (off start : Nat) (earlier : off < start) (fits : start ≤ 1056) :
    128 ≤ (root + BitVec.ofNat 64 off - (root + BitVec.ofNat 64 start)).toNat := by
  rw [← BitVec.sub_sub, BitVec.add_comm root, BitVec.add_sub_cancel, BitVec.toNat_sub, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start < 2^64), Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : 2^64 - start + off < 2^64)]
  omega

set_option maxRecDepth 8192 in
theorem ordinaryFinalReturnFrame {base : Word} (call : Invocation base) :
    SeedFrameReturn .finalize call.finalEntryState (finalReturning (finalOutput call.finalEntryState call.lengthWord)) := by
  let entry := call.finalEntryState
  let out := finalOutput entry call.lengthWord
  let ready := finalReturning out
  let root := call.memory.frame.base
  let s := call.view
  have geometry := ordinaryFinalSite call
  have last := ordinaryLast call
  have loop := ordinaryDigestLoop call
  have store := emitDigest_effect call.digestLoop loop.grants 8 (by decide)
  have zero (s : Arm64.State) : (finalReturning s).mem = s.mem ∧ (finalReturning s).sp = s.sp ∧
      (finalReturning s).status = s.status := ⟨rfl, rfl, rfl⟩
  have reset (s : Arm64.State) : (runDecoded digestReset s).sp = s.sp := rfl
  have startStack : call.digestLoop.sp = s.sp - 400#64 :=
    (reset _).trans (last.compression.result.stack.trans last.inputs.stack)
  have rootSlot : entry.sp - 96#64 = root + BitVec.ofNat 64 656 := by
    rw [show entry.sp = _ from geometry.stack, BitVec.sub_sub, show (304#64 + 96#64 : Word) = 400#64 from rfl]
    exact frameAddress s 400 (by decide)
  have saveMemory : call.finalStart.mem = frameMem entry 96#64 :=
    (finalArgs_effect (finalSaved entry)).memory.trans (seedFrame_enter .finalize entry geometry.frame).memory
  have bodyStack : ready.sp = entry.sp - 96#64 - SeedRoutine.finalize.locals := by
    calc
      ready.sp = s.sp - 400#64 := (zero _).2.1.trans (store.stack.trans startStack)
      _ = _ := by rw [show entry.sp = _ from geometry.stack, SeedRoutine.locals, BitVec.sub_zero, BitVec.sub_sub]; rfl
  refine ⟨geometry.frame.bottom, bodyStack, ?_, ?_, (zero _).2.2.trans (store.status.trans (loop.live.trans geometry.running.symm))⟩
  · intro i
    rw [rootSlot, BitVec.add_assoc, ← BitVec.ofNat_add]
    have after : ready.mem = _ := (zero _).1.trans store.memory
    rw [after]
    apply writeWords_canRead
    obtain ⟨_, native⟩ := loop.path
    exact native.keepsReadable _ _ (call.spanRead _ call.caller.memory.frameValid
      (fun _ h => .inr (.inr h)) _ 8 (by change 656 + 8 * i.val + 8 ≤ 1056; have := i.isLt; omega))
  · intro i
    have saved := writeWords_word entry.mem (entry.sp - 96#64) (fun k => entry.readReg64 (savedRegister k))
      12 i.val i.isLt (by decide)
    have stored : (frameMem entry 96#64).read64 (entry.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
        entry.readReg64 (savedRegister i.val) := saved
    refine Eq.trans ?_ stored
    apply read64_eq_of_cells
    intro j
    let p := entry.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    let off := 656 + (8 * i.val + j.val)
    have pos : p = root + BitVec.ofNat 64 off := by
      rw [show p = entry.sp - 96#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val from rfl,
        rootSlot, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
    have inside : off < 752 := by dsimp [off]; have := i.isLt; have := j.isLt; omega
    have work : 640 ≤ (p - (s.sp - 400#64 - 640#64)).toNat := by
      have start : s.sp - 400#64 - 640#64 = root + 16#64 := by
        rw [BitVec.sub_sub, show (400#64 + 640#64 : Word) = 1040#64 from rfl]
        exact frameAddress s 1040 (by decide)
      rw [pos, start, ← BitVec.sub_sub, BitVec.add_comm root, BitVec.add_sub_cancel, BitVec.toNat_sub_of_le]
      · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64)]
        change 640 ≤ off - 16
        dsimp [off]; omega
      · rw [BitVec.le_def]
        change 16 ≤ (BitVec.ofNat 64 off).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64)]
        dsimp [off]; omega
    have chain : 64 ≤ (p - (s.sp - 304#64)).toNat := by
      rw [pos, frameAddress s 304 (by decide)]
      exact (by decide : 64 ≤ 128).trans (earlierSlot _ off 752 inside (by decide))
    have pad : 128 ≤ (p - (s.sp - 304#64 + 72#64)).toNat := by
      rw [pos, frameAddress s 304 (by decide), BitVec.add_assoc]
      exact earlierSlot _ off 824 (by omega) (by decide)
    have digest : 64 ≤ (p - s.readReg64 .x1).toNat :=
      caller_outside_delta call.memory.digest call.caller.memory.digestValid p (fun hit =>
        call.caller.memory.digestFrame p ⟨hit, pos.symm ▸ caller_region_contains_offset _ call.caller.memory.frameValid
          off (by change off < 1056; omega)⟩)
    exact (congrArg (fun m : Arm64.Memory => m.cells p) (zero _).1).trans
      ((ordinaryFinal_frame call p work chain pad digest).trans (congrArg (fun m : Arm64.Memory => m.cells p) saveMemory))

end Crypto.SHA512Blocks.ARM64.Caller
