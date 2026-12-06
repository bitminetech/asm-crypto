import Proofs.SHA512Block.ARM64SeedWrapperBuffer
import Proofs.SHA512Block.ARM64SeedPadHashFrame

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta write64_cells_outside addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.Reference.SHA512Block (Word initial)

private theorem belowStoreDistance (root : Word) (i : Fin 64) (off : Nat) (extent : 64 ≤ off) (limit : off ≤ 72) :
    32 ≤ (root + BitVec.ofNat 64 i.val - (root + BitVec.ofNat 64 off)).toNat := by
  have shape : root + BitVec.ofNat 64 i.val - (root + BitVec.ofNat 64 off) =
      BitVec.ofNat 64 i.val - BitVec.ofNat 64 off := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
    calc
      _ = (root + -root) + (BitVec.ofNat 64 i.val + -(BitVec.ofNat 64 off)) := by ac_rfl
      _ = _ := by rw [BitVec.add_neg_eq_sub, BitVec.sub_self, BitVec.zero_add]
  rw [shape, BitVec.toNat_sub]
  have a : (BitVec.ofNat 64 i.val).toNat = i.val := Nat.mod_eq_of_lt (by have := i.isLt; omega)
  have b : (BitVec.ofNat 64 off).toNat = off := Nat.mod_eq_of_lt (by omega)
  rw [a, b, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  have := i.isLt
  omega

private theorem frameAbove (s : Arm64.State) (i : Fin 64) :
    (frameMem s 96#64).cells (s.sp + BitVec.ofNat 64 i.val) = s.mem.cells (s.sp + BitVec.ofNat 64 i.val) := by
  apply writeWords_outside
  have address : s.sp + BitVec.ofNat 64 i.val = s.sp - 96#64 + BitVec.ofNat 64 (96 + i.val) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [address, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  omega

attribute [local irreducible] updateSaved updateCopied updateCopyStart updateReturned copySeedBuffer finalStarted wrapperPadStart

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem update_keepsHash (s : Arm64.State) (place : SeedUpdatePlacement s) (ctx : s.readReg64 .x0 = s.sp)
    (i : Fin 64) :
    let p := s.sp + BitVec.ofNat 64 i.val
    (updateReturned s).mem.cells p = s.mem.cells p := by
  let p := s.sp + BitVec.ofNat 64 i.val
  let start := updateCopyStart s
  have frame := seedFrame_enter .update s place.prologue
  have front := updateFront_effect (updateSaved s) place.front
  have tail := updateTail_effect (updateFrontDone s) front.count
  have mem : start.mem = (frameMem s 96#64).write64 (s.sp + 64#64) 32#64 := by
    have prep : start.mem = (updateFrontDone s).mem := by
      unfold start updateCopyStart updateShortDone
      exact tail.memory
    have written : (updateFrontDone s).mem =
        (updateSaved s).mem.write64 ((updateSaved s).readReg64 .x0 + 64#64) 32#64 := front.memory
    have original : (updateSaved s).mem = frameMem s 96#64 := by unfold updateSaved; exact frame.memory
    have addr : (updateSaved s).readReg64 .x0 = s.sp := by
      unfold updateSaved
      exact frame.first.trans ctx
    rw [prep, written, original, addr]
  have startKept : start.mem.cells p = s.mem.cells p := by
    rw [mem, write64_cells_outside _ _ _ _ ((by decide : 8 ≤ 32).trans
      (belowStoreDistance s.sp i 64 (by decide) (by decide)))]
    exact frameAbove s i
  have outside : 32 ≤ (p - start.readReg64 .x11).toNat := by
    rw [show start.readReg64 .x11 = _ from updateCopiedDestination s place, ctx]
    exact belowStoreDistance s.sp i 72 (by decide) (by decide)
  have copied (t : Arm64.State) (access : SeedCopyGrants t)
      (away : 32 ≤ (p - t.readReg64 .x11).toNat) :
      (copySeedBuffer t).mem.cells p = t.mem.cells p :=
    (copySeedBuffer_data t access).2.2 p away
  have kept : (updateCopied s).mem.cells p = start.mem.cells p := by
    unfold updateCopied
    exact copied (updateCopyStart s) place.copy outside
  exact (congrArg (fun m : Arm64.Memory => m.cells p) (updateRestores s place).2).trans
    (kept.trans startKept)

private theorem finalSaved_keepsHash (s : Arm64.State) (place : SeedFrameGrants s)
    (i : Fin 64) :
    (finalStarted s).mem.cells (s.sp + BitVec.ofNat 64 i.val) = s.mem.cells (s.sp + BitVec.ofNat 64 i.val) := by
  have saved : (finalStarted s).mem = frameMem s 96#64 := by
    unfold finalStarted
    exact (finalArgs_effect (finalSaved s)).memory.trans (seedFrame_enter .finalize s place).memory
  rw [saved]
  exact frameAbove s i

theorem initContext (s : Arm64.State) : (wrapperInitEntry s).readReg64 .x0 = (wrapperInitEntry s).sp := by
  have args (t : Arm64.State) :
      let entry := wrapperCallee .init (runDecoded wrapperInitArgs t)
      entry.readReg64 .x0 = entry.sp := by
    simp (config := {decide := true}) [wrapperCallee, WrapperCall.branch, wrapperInitArgs, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write]
  exact args (wrapperSaved s)

private theorem wrapperUpdateSP (s : Arm64.State) : (wrapperUpdateEntry s).sp = (wrapperInitialized s).sp := by
  have step (t : Arm64.State) : (wrapperCallee .update (runDecoded wrapperUpdateArgs t)).sp = t.sp := rfl
  exact step (wrapperInitialized s)

private theorem ctxView {base s} (place : WrapperPlacement base s) :
    let p := (wrapperInitEntry s).readReg64 .x0
    (wrapperFinalEntry s).readReg64 .x0 = p ∧ (wrapperFinalEntry s).sp = p ∧
      (wrapperUpdateEntry s).sp = p := by
  let up := wrapperUpdateEntry s
  let f := wrapperFinalEntry s
  have afterInit : (wrapperInitialized s).sp = (wrapperInitEntry s).sp :=
    (Crypto.SHA512.ARM64.arm_effect _ place.init).2.2.2.1
  have init := (wrapperUpdateSP s).trans (afterInit.trans (initContext s).symm)
  have updated : (wrapperUpdated s).sp = up.sp := (updateRestores up place.update).1
  have final := contextFinal s
  exact ⟨final.1.trans (updated.trans init), final.2.1.trans (updated.trans init), init⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem wrapperBlock_hashCells {base s} (place : WrapperPlacement base s) :
    let ctx := (wrapperInitEntry s).readReg64 .x0
    (finalBlockEntry (wrapperPadStart s)).readReg64 .x0 = ctx ∧
      ∀ i : Fin 64, (finalBlockEntry (wrapperPadStart s)).mem.cells (ctx + BitVec.ofNat 64 i.val) =
        (wrapperInitialized s).mem.cells (ctx + BitVec.ofNat 64 i.val) := by
  let ctx := (wrapperInitEntry s).readReg64 .x0
  let final := wrapperFinalEntry s
  let pad := finalStarted final
  let block := finalBlockEntry pad
  have c := ctxView place
  have start := finalStart_effect final place.finalize.prologue
  have x19 : pad.readReg64 .x19 = ctx := start.1.trans c.1
  have delta : pad.readReg64 .x21 = pad.readReg64 .x19 + 72#64 :=
    start.2.2.trans (congrArg (· + 72#64) start.1.symm)
  have padKeeps := finalBlockEntry_hashCells pad place.finalize.body.padding delta
  unfold wrapperPadStart
  refine ⟨padKeeps.1.trans x19, ?_⟩
  intro i
  have native := (contextFinal s).2.2
  have same : block.mem.cells (ctx + BitVec.ofNat 64 i.val) = pad.mem.cells (ctx + BitVec.ofNat 64 i.val) := by
    have preserved := padKeeps.2 i
    rw [x19] at preserved
    exact preserved
  have afterFinalSave : pad.mem.cells (ctx + BitVec.ofNat 64 i.val) = final.mem.cells (ctx + BitVec.ofNat 64 i.val) := by
    have sp : final.sp = ctx := c.2.1
    rw [← sp]
    exact finalSaved_keepsHash final place.finalize.prologue i
  have afterUpdate : (wrapperUpdated s).mem.cells (ctx + BitVec.ofNat 64 i.val) =
      (wrapperUpdateEntry s).mem.cells (ctx + BitVec.ofNat 64 i.val) := by
    have sp : (wrapperUpdateEntry s).sp = ctx := c.2.2
    rw [← sp]
    unfold wrapperUpdated
    exact update_keepsHash _ place.update (contextUpdate s) i
  have beforeUpdate : (wrapperUpdateEntry s).mem = (wrapperInitialized s).mem := by
    have call (t : Arm64.State) : (wrapperCallee .update t).mem = t.mem := rfl
    have args (t : Arm64.State) : (runDecoded wrapperUpdateArgs t).mem = t.mem := rfl
    exact (call (wrapperUpdateSite s)).trans (args _)
  exact same.trans (afterFinalSave.trans ((congrArg (fun m : Arm64.Memory => m.cells _) native).trans
    (afterUpdate.trans (congrArg (fun m : Arm64.Memory => m.cells _) beforeUpdate))))

private theorem inputHash_of_words (s : Arm64.State)
    (words : ∀ i : Fin 8, digestWord s i.val = initial.words.get i) : inputHash s = initial := by
  unfold inputHash
  rw [show digestWord s 0 = _ from words 0, show digestWord s 1 = _ from words 1,
    show digestWord s 2 = _ from words 2, show digestWord s 3 = _ from words 3,
    show digestWord s 4 = _ from words 4, show digestWord s 5 = _ from words 5,
    show digestWord s 6 = _ from words 6, show digestWord s 7 = _ from words 7]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem wrapperInputHash_fromIV {base s} (place : WrapperPlacement base s)
    (source : ∀ i : Fin 8, Crypto.SHA512.ARM64.readIV (wrapperInitEntry s) i.val = initial.words.get i) :
    inputHash (finalBlockEntry (wrapperPadStart s)) = initial := by
  have cells := wrapperBlock_hashCells place
  let entry := wrapperInitEntry s
  let block := finalBlockEntry (wrapperPadStart s)
  have stored : (wrapperInitialized s).mem =
      writeWords entry.mem (entry.readReg64 .x0) (Crypto.SHA512.ARM64.outputWord entry) 9 :=
    (Crypto.SHA512.ARM64.arm_effect entry place.init).1
  apply inputHash_of_words block
  intro i
  let p := entry.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)
  have loc : block.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val) = p :=
    congrArg (· + BitVec.ofNat 64 (8 * i.val)) cells.1
  have kept : block.mem.read64 p = (wrapperInitialized s).mem.read64 p := by
    apply read64_eq_of_cells
    intro j
    unfold p
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact cells.2 ⟨8 * i.val + j.val, by have := i.isLt; omega⟩
  have written : (wrapperInitialized s).mem.read64 p = Crypto.SHA512.ARM64.readIV entry i.val := by
    unfold p
    rw [stored, writeWords_word _ _ _ 9 i.val (by have := i.isLt; omega) (by decide),
      Crypto.SHA512.ARM64.outputWord, if_pos i.isLt]
  exact (congrArg block.mem.read64 loc).trans (kept.trans (written.trans (source i)))

end Crypto.SHA512Block.ARM64
