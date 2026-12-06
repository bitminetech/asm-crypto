import Proofs.SHA512Block.ARM64SeedWrapperBuffer

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta addWithCarry64_add write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside read64_eq_of_cells)
open Crypto.Reference.SHA512Block (Word)

private theorem initArgs_view (s : Arm64.State) :
    let out := wrapperCallee .init (runDecoded wrapperInitArgs s)
    out.sp = s.sp ∧ out.mem = s.mem ∧
      out.readReg64 .x19 = s.readReg64 .x0 ∧ out.readReg64 .x0 = s.sp := by
  simp (config := {decide := true}) [wrapperCallee, WrapperCall.branch, wrapperInitArgs, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write]

private theorem updateArgs_view (s : Arm64.State) :
    let out := wrapperCallee .update (runDecoded wrapperUpdateArgs s)
    out.sp = s.sp ∧ out.mem = s.mem ∧ out.readReg64 .x1 = s.readReg64 .x19 := by
  simp (config := {decide := true}) [wrapperCallee, WrapperCall.branch, wrapperUpdateArgs, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write]

private theorem aboveStore (root : Word) (i : Fin 56) (delta : Nat) (small : delta ≤ 400) :
    (root + BitVec.ofNat 64 i.val - (root - BitVec.ofNat 64 delta)).toNat = delta + i.val := by
  have p : root + BitVec.ofNat 64 i.val = root - BitVec.ofNat 64 delta + BitVec.ofNat 64 (delta + i.val) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [p, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]

private theorem frameKeepsDescriptor (s : Arm64.State) (root : Word) (d : Nat) (small : d + 96 ≤ 400)
    (stack : s.sp - 96#64 = root - BitVec.ofNat 64 (d + 96)) (i : Fin 56) :
    (frameMem s 96#64).cells (root + BitVec.ofNat 64 i.val) =
      s.mem.cells (root + BitVec.ofNat 64 i.val) := by
  apply writeWords_outside
  rw [stack, aboveStore _ _ _ small]
  omega

attribute [local irreducible] wrapperSaved wrapperInitEntry wrapperInitialized wrapperUpdateEntry

set_option maxRecDepth 8192 in
theorem wrapperDescriptor_afterInit (s : Arm64.State)
    (frameGrant : SeedFrameGrants s) (initGrant : Crypto.SHA512.ARM64.Operands (wrapperInitEntry s))
    (descriptor : s.readReg64 .x0 = s.sp) :
    (wrapperUpdateEntry s).sp = s.sp - 304#64 ∧
      (wrapperUpdateEntry s).readReg64 .x1 = s.sp ∧
      ∀ i : Fin 56,
        (wrapperUpdateEntry s).mem.cells (s.sp + BitVec.ofNat 64 i.val) =
          s.mem.cells (s.sp + BitVec.ofNat 64 i.val) := by
  let saved := wrapperSaved s
  let entry := wrapperInitEntry s
  let initialized := wrapperInitialized s
  let up := wrapperUpdateEntry s
  have frame := seedFrame_enter .wrapper s frameGrant
  have savedSP : saved.sp = s.sp - 304#64 := by
    unfold saved wrapperSaved
    rw [frame.stack, SeedRoutine.locals, BitVec.sub_sub]
    rfl
  have start : entry.sp = saved.sp ∧ entry.mem = saved.mem ∧
      entry.readReg64 .x19 = saved.readReg64 .x0 ∧ entry.readReg64 .x0 = saved.sp := by
    unfold entry wrapperInitEntry wrapperInitSite
    exact initArgs_view saved
  have actual := Crypto.SHA512.ARM64.arm_effect entry initGrant
  have after : up.sp = initialized.sp ∧ up.mem = initialized.mem ∧
      up.readReg64 .x1 = initialized.readReg64 .x19 := by
    unfold up wrapperUpdateEntry wrapperUpdateSite
    exact updateArgs_view initialized
  have retained : initialized.readReg64 .x19 = entry.readReg64 .x19 := by
    unfold initialized wrapperInitialized
    exact (Crypto.SHA512.ARM64.arm_frame entry).regs 19 (by decide)
  have afterInitSP : initialized.sp = entry.sp := by
    unfold initialized wrapperInitialized
    exact actual.2.2.2.1
  have savedInput : saved.readReg64 .x0 = s.readReg64 .x0 := by
    unfold saved wrapperSaved
    exact frame.first
  refine ⟨after.1.trans (afterInitSP.trans (start.1.trans savedSP)),
    after.2.2.trans (retained.trans (start.2.2.1.trans (savedInput.trans descriptor))), ?_⟩
  intro i
  let p := s.sp + BitVec.ofNat 64 i.val
  have written : initialized.mem = Crypto.HMACSHA256.ARM64.writeWords entry.mem
      (s.sp - 304#64) (Crypto.SHA512.ARM64.outputWord entry) 9 := by
    have addr : entry.readReg64 .x0 = s.sp - 304#64 := start.2.2.2.trans savedSP
    unfold initialized wrapperInitialized
    exact actual.1.trans (congrArg (fun ptr => Crypto.HMACSHA256.ARM64.writeWords entry.mem ptr
      (Crypto.SHA512.ARM64.outputWord entry) 9) addr)
  have before : saved.mem = frameMem s 96#64 := by unfold saved wrapperSaved; exact frame.memory
  have keepInit : initialized.mem.cells p = entry.mem.cells p := by
    rw [written]
    apply writeWords_outside
    unfold p
    rw [aboveStore s.sp i 304 (by decide)]
    omega
  have keepFrame : saved.mem.cells p = s.mem.cells p :=
    (congrArg (fun m : Arm64.Memory => m.cells p) before).trans
      (frameKeepsDescriptor s s.sp 0 (by decide) rfl i)
  exact (congrArg (fun m : Arm64.Memory => m.cells p) after.2.1).trans
    (keepInit.trans ((congrArg (fun m : Arm64.Memory => m.cells p) start.2.1).trans keepFrame))

theorem wrapperDescriptor_atUpdate {base s} (place : WrapperPlacement base s)
    (descriptor : s.readReg64 .x0 = s.sp) :
    (wrapperUpdateEntry s).sp = s.sp - 304#64 ∧
      (wrapperUpdateEntry s).readReg64 .x1 = s.sp ∧
      ∀ i : Fin 56,
        (wrapperUpdateEntry s).mem.cells (s.sp + BitVec.ofNat 64 i.val) =
          s.mem.cells (s.sp + BitVec.ofNat 64 i.val) :=
  wrapperDescriptor_afterInit s place.entryFrame place.init descriptor

attribute [local irreducible] updateSaved updateFrontDone updateCopyStart

set_option maxRecDepth 8192 in
theorem updateCopy_readsDescriptor (s : Arm64.State) (place : SeedUpdatePlacement s) (root : Word)
    (stack : s.sp = root - 304#64) (descriptor : s.readReg64 .x1 = root)
    (context : s.readReg64 .x0 = s.sp)
    (offset : s.mem.read64 (root + 8#64) = 24#64) :
    (updateCopyStart s).readReg64 .x20 = root + 24#64 ∧
      ∀ i : Fin 32,
        (updateCopyStart s).mem.cells (root + 24#64 + BitVec.ofNat 64 i.val) =
          s.mem.cells (root + 24#64 + BitVec.ofNat 64 i.val) := by
  let saved := updateSaved s
  let frontDone := updateFrontDone s
  have frame := seedFrame_enter .update s place.prologue
  have front : UpdateFrontView saved frontDone := by
    unfold frontDone updateFrontDone
    exact updateFront_effect saved place.front
  have tail : UpdateTailView frontDone (updateCopyStart s) := by
    unfold updateCopyStart updateShortDone
    exact updateTail_effect frontDone front.count
  have mem : saved.mem = frameMem s 96#64 := by unfold saved updateSaved; exact frame.memory
  have loc : saved.readReg64 .x1 = root := by unfold saved updateSaved; exact frame.second.trans descriptor
  have stackSlot : s.sp - 96#64 = root - BitVec.ofNat 64 (304 + 96) := by
    rw [stack, BitVec.sub_sub]
    rfl
  have kept (i : Fin 56) := (congrArg (fun m : Arm64.Memory => m.cells (root + BitVec.ofNat 64 i.val)) mem).trans
    (frameKeepsDescriptor s root 304 (by decide) stackSlot i)
  have off : saved.mem.read64 (root + 8#64) = 24#64 := by
    rw [← offset]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    exact kept ⟨8 + j.val, by have := j.isLt; omega⟩
  refine ⟨tail.source.trans (front.source.trans ?_), ?_⟩
  · rw [loc, off]
  · intro i
    let p := root + BitVec.ofNat 64 (24 + i.val)
    have form : root + 24#64 + BitVec.ofNat 64 i.val = p := by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 24 = 24#64 from rfl, ← BitVec.ofNat_add]
    rw [form]
    have writeAt : saved.readReg64 .x0 + 64#64 = root - BitVec.ofNat 64 240 := by
      have c : saved.readReg64 .x0 = s.sp := by unfold saved updateSaved; exact frame.first.trans context
      rw [c, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
      rfl
    have bytes : (updateCopyStart s).mem =
        saved.mem.write64 (root - BitVec.ofNat 64 240) 32#64 :=
      tail.memory.trans (front.memory.trans (congrArg (fun a => saved.mem.write64 a 32#64) writeAt))
    have outside : 8 ≤ (p - (root - BitVec.ofNat 64 240)).toNat := by
      unfold p
      rw [aboveStore root ⟨24 + i.val, by have := i.isLt; omega⟩ 240 (by decide)]
      omega
    exact (congrArg (fun m : Arm64.Memory => m.cells p) bytes).trans
      ((write64_cells_outside _ _ _ _ outside).trans (kept ⟨24 + i.val, by have := i.isLt; omega⟩))

theorem updateSaved_descriptorOffset (s : Arm64.State) (place : SeedUpdatePlacement s) (root : Word)
    (stack : s.sp = root - 304#64)
    (offset : s.mem.read64 (root + 8#64) = 24#64) :
    (updateSaved s).mem.read64 (root + 8#64) = 24#64 := by
  let saved := updateSaved s
  have mem : saved.mem = frameMem s 96#64 := by
    unfold saved updateSaved
    exact (seedFrame_enter .update s place.prologue).memory
  have slot : s.sp - 96#64 = root - BitVec.ofNat 64 (304 + 96) := by
    rw [stack, BitVec.sub_sub]
    rfl
  rw [← offset]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
  let i : Fin 56 := ⟨8 + j.val, by have := j.isLt; omega⟩
  have cell : (updateSaved s).mem.cells (root + BitVec.ofNat 64 i.val) =
      (frameMem s 96#64).cells (root + BitVec.ofNat 64 i.val) :=
    congrArg (fun m : Arm64.Memory => m.cells (root + BitVec.ofNat 64 i.val)) mem
  exact cell.trans (frameKeepsDescriptor s root 304 (by decide) slot i)

set_option maxRecDepth 8192 in
theorem wrapperPrefix_afterSave (s : Arm64.State)
    (frameGrant : SeedFrameGrants s) (initGrant : Crypto.SHA512.ARM64.Operands (wrapperInitEntry s)) (p : Word)
    (initOutside : 72 ≤ (p - (s.sp - 304#64)).toNat) :
    (wrapperUpdateEntry s).sp = s.sp - 304#64 ∧
      (wrapperUpdateEntry s).mem.cells p = (wrapperSaved s).mem.cells p := by
  let saved := wrapperSaved s
  let entry := wrapperInitEntry s
  let initialized := wrapperInitialized s
  let up := wrapperUpdateEntry s
  have frame := seedFrame_enter .wrapper s frameGrant
  have savedSP : saved.sp = s.sp - 304#64 := by
    unfold saved wrapperSaved
    rw [frame.stack, SeedRoutine.locals, BitVec.sub_sub]
    rfl
  have call := initArgs_view saved
  have before : entry.sp = saved.sp ∧ entry.mem = saved.mem ∧ entry.readReg64 .x0 = saved.sp := by
    unfold entry wrapperInitEntry wrapperInitSite
    exact ⟨call.1, call.2.1, call.2.2.2⟩
  have actual := Crypto.SHA512.ARM64.arm_effect entry initGrant
  have after : up.sp = initialized.sp ∧ up.mem = initialized.mem := by
    unfold up wrapperUpdateEntry wrapperUpdateSite
    have effect := updateArgs_view initialized
    exact ⟨effect.1, effect.2.1⟩
  have afterInitSP : initialized.sp = entry.sp := by
    unfold initialized wrapperInitialized
    exact actual.2.2.2.1
  refine ⟨after.1.trans (afterInitSP.trans (before.1.trans savedSP)), ?_⟩
  have wrote : initialized.mem = Crypto.HMACSHA256.ARM64.writeWords entry.mem
      (s.sp - 304#64) (Crypto.SHA512.ARM64.outputWord entry) 9 := by
    have destination : entry.readReg64 .x0 = s.sp - 304#64 := before.2.2.trans savedSP
    unfold initialized wrapperInitialized
    exact actual.1.trans (congrArg (fun ptr => Crypto.HMACSHA256.ARM64.writeWords entry.mem ptr
      (Crypto.SHA512.ARM64.outputWord entry) 9) destination)
  have keptInit : initialized.mem.cells p = entry.mem.cells p := by
    rw [wrote]
    exact writeWords_outside _ _ _ 9 _ initOutside
  exact (congrArg (fun m : Arm64.Memory => m.cells p) after.2).trans
    (keptInit.trans (congrArg (fun m : Arm64.Memory => m.cells p) before.2.1))

set_option maxRecDepth 8192 in
theorem wrapperPrefix_keepsOutside {base s} (place : WrapperPlacement base s) (p : Word)
    (saveOutside : 96 ≤ (p - (s.sp - 96#64)).toNat)
    (initOutside : 72 ≤ (p - (s.sp - 304#64)).toNat) :
    (wrapperUpdateEntry s).sp = s.sp - 304#64 ∧
      (wrapperUpdateEntry s).mem.cells p = s.mem.cells p := by
  have pre := wrapperPrefix_afterSave s place.entryFrame place.init p initOutside
  have frame : (wrapperSaved s).mem = frameMem s 96#64 := by
    unfold wrapperSaved
    exact (seedFrame_enter .wrapper s place.entryFrame).memory
  exact ⟨pre.1, pre.2.trans ((congrArg (fun m : Arm64.Memory => m.cells p) frame).trans
    (writeWords_outside _ _ _ 12 _ saveOutside))⟩

end Crypto.SHA512Block.ARM64
