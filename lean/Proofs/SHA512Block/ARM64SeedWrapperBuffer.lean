import Proofs.SHA512Block.ARM64SeedWrapperOutput

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords_outside)
open Crypto.Reference.SHA512Block (Word)

private theorem callKeepsContext (call : WrapperCall) (s : Arm64.State) :
    (wrapperCallee call s).readReg64 .x0 = s.readReg64 .x0 ∧
      (wrapperCallee call s).sp = s.sp ∧ (wrapperCallee call s).mem = s.mem := by
  cases call <;> exact ⟨rfl,rfl,rfl⟩

private theorem updateArgs_context (s : Arm64.State) :
    let out := runDecoded wrapperUpdateArgs s
    out.readReg64 .x0 = s.sp ∧ out.sp = s.sp := by
  simp (config := {decide := true}) [wrapperUpdateArgs, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execAddSubImm,
    Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem finalArgs_context (s : Arm64.State) :
    let out := runDecoded wrapperFinalArgs s
    out.readReg64 .x0 = s.sp ∧ out.sp = s.sp ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [wrapperFinalArgs, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execAddSubImm,
    Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

theorem contextUpdate (s : Arm64.State) :
    (wrapperUpdateEntry s).readReg64 .x0 = (wrapperUpdateEntry s).sp := by
  have args := updateArgs_context (wrapperInitialized s)
  have call := callKeepsContext .update (wrapperUpdateSite s)
  exact call.1.trans (args.1.trans ((call.2.1.trans args.2).symm))

theorem contextFinal (s : Arm64.State) :
    (wrapperFinalEntry s).readReg64 .x0 = (wrapperUpdated s).sp ∧
      (wrapperFinalEntry s).sp = (wrapperUpdated s).sp ∧ (wrapperFinalEntry s).mem = (wrapperUpdated s).mem := by
  have args := finalArgs_context (wrapperUpdated s)
  have call := callKeepsContext .finalize (wrapperFinalSite s)
  exact ⟨call.1.trans args.1, call.2.1.trans args.2.1, call.2.2.trans args.2.2⟩

theorem updateCopiedDestination (s : Arm64.State) (place : SeedUpdatePlacement s) :
    (updateCopyStart s).readReg64 .x11 = s.readReg64 .x0 + 72#64 := by
  have start := seedFrame_enter .update s place.prologue
  have front := updateFront_effect (updateSaved s) place.front
  have tail := updateTail_effect (updateFrontDone s) front.count
  exact tail.target.trans (congrArg (· + 72#64) (front.context.trans start.first))

private theorem statusWordKeepsMemory (s : Arm64.State) : (runDecoded seedStatusZero s).mem = s.mem := rfl

attribute [local irreducible] wrapperFinalEntry wrapperUpdated wrapperPadStart updateCopyStart

set_option maxRecDepth 8192 in
theorem updateRestores (s : Arm64.State) (place : SeedUpdatePlacement s) :
    (updateReturned s).sp = s.sp ∧ (updateReturned s).mem = (updateCopied s).mem := by
  have result := seedFrame_leave .update s (updateReturning s) place.epilogue
  exact ⟨result.stack, result.memory.trans (statusWordKeepsMemory (updateCopied s))⟩

private theorem finalizeInputBuffer (s : Arm64.State) (frame : SeedFrameGrants s) (atSP : s.readReg64 .x0 = s.sp)
    (i : Fin 32) :
    (finalStarted s).mem.read8 (s.readReg64 .x0 + 72#64 + BitVec.ofNat 64 i.val) =
      s.mem.read8 (s.readReg64 .x0 + 72#64 + BitVec.ofNat 64 i.val) := by
  let p := s.readReg64 .x0 + 72#64 + BitVec.ofNat 64 i.val
  have same : (finalStarted s).mem = frameMem s 96#64 :=
    (finalArgs_effect (finalSaved s)).memory.trans (seedFrame_enter .finalize s frame).memory
  have offset : p = s.sp - 96#64 + BitVec.ofNat 64 (168 + i.val) := by
    unfold p
    rw [atSP, BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 168 = 96#64 + 72#64 from rfl,
      ← BitVec.add_assoc, BitVec.sub_add_cancel]
  have outside : 96 ≤ (p - (s.sp - 96#64)).toNat := by
    rw [offset, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    omega
  have held : (finalStarted s).mem.cells p = s.mem.cells p := by
    rw [same]
    exact writeWords_outside _ _ _ 12 _ outside
  change (finalStarted s).mem.read8 p = s.mem.read8 p
  simp only [Arm64.Memory.read8, held]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem wrapperPadStart_bufferFromUpdate {base s seed} (place : WrapperPlacement base s)
    (input : ∀ i : Fin 32, (updateCopyStart (wrapperUpdateEntry s)).mem.read8
      ((updateCopyStart (wrapperUpdateEntry s)).readReg64 .x20 + BitVec.ofNat 64 i.val) =
        (seed : Vector UInt8 32)[i.val].toBitVec) :
    ∀ i : Fin 32, (wrapperPadStart s).mem.read8
      ((wrapperPadStart s).readReg64 .x21 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec := by
  intro i
  let ctx := wrapperUpdateEntry s
  let f := wrapperFinalEntry s
  let start := updateCopyStart ctx
  have restored : (wrapperUpdated s).sp = ctx.sp ∧ (wrapperUpdated s).mem = (updateCopied ctx).mem := by
    unfold wrapperUpdated
    exact updateRestores ctx place.update
  have layout := contextFinal s
  have atSP : f.readReg64 .x0 = f.sp := layout.1.trans layout.2.1.symm
  have context : f.readReg64 .x0 = ctx.readReg64 .x0 :=
    layout.1.trans (restored.1.trans (contextUpdate s).symm)
  have dest : start.readReg64 .x11 = ctx.readReg64 .x0 + 72#64 := updateCopiedDestination ctx place.update
  have finalBuffer : (wrapperPadStart s).readReg64 .x21 = f.readReg64 .x0 + 72#64 := by
    unfold wrapperPadStart
    exact (finalStart_effect f place.finalize.prologue).2.2
  have data := (copySeedBuffer_data start place.update.copy).2.1 i
  have padMemory : (wrapperPadStart s).mem.read8 (f.readReg64 .x0 + 72#64 + BitVec.ofNat 64 i.val) =
      f.mem.read8 (f.readReg64 .x0 + 72#64 + BitVec.ofNat 64 i.val) := by
    unfold wrapperPadStart
    exact finalizeInputBuffer f place.finalize.prologue atSP i
  rw [finalBuffer, padMemory, show f.mem = (updateCopied ctx).mem from layout.2.2.trans restored.2, context, ← dest]
  exact data.trans (input i)

structure SeedWrapperSource (s : Arm64.State) (seed : Vector UInt8 32) : Prop where
  input : ∀ i : Fin 32, (updateCopyStart (wrapperUpdateEntry s)).mem.read8
    ((updateCopyStart (wrapperUpdateEntry s)).readReg64 .x20 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec
  iv : inputHash (finalBlockEntry (wrapperPadStart s)) = Crypto.Reference.SHA512Block.initial

theorem seedWrapperData_fromSource {base s seed} (path : WrapperPlacement base s)
    (source : SeedWrapperSource s seed) : SeedWrapperData s seed :=
  seedWrapperData_fromContent path ⟨wrapperPadStart_bufferFromUpdate path source.input, source.iv⟩

end Crypto.SHA512Block.ARM64
