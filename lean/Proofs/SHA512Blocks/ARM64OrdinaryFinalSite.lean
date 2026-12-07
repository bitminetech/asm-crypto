import Proofs.SHA512Blocks.ARM64OrdinaryTailFrame
import Proofs.SHA512Blocks.ARM64WrapperPath

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

def Invocation.lengthWord {base : Word} (call : Invocation base) : Word := BitVec.ofNat 64 call.message.bytes.size

theorem Invocation.lengthValue {base : Word} (call : Invocation base) :
    call.lengthWord.toNat = call.message.bytes.size := by
  unfold Invocation.lengthWord
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt call.caller.memory.countFits]

def Invocation.finalEntryState {base : Word} (call : Invocation base) := arbitraryFinalEntry call.view call.lengthWord
def Invocation.updatedState {base : Word} (call : Invocation base) := arbitraryUpdated call.view call.lengthWord

theorem ordinaryUpdate_replays {base : Word} (call : Invocation base) :
    LinkedPath call.view call.updatedState ∧ SeedFrameRestored (updateEntry call.view)
      (updateReady call.updateTailSite (call.message.bytes.size % 128)) call.updatedState := by
  have stage := ordinaryUpdateStage call
  have front := ordinaryUpdateFront call
  have grants := ordinaryDispatchGrants call
  have tail := ordinaryUpdateTailGrants call
  have length := call.lengthValue
  have copy : UpdateTailGrants (updateEntry call.view) call.updateTailSite (call.lengthWord.toNat % 128) :=
    (congrArg (fun n => UpdateTailGrants (updateEntry call.view) call.updateTailSite (n % 128)) length).mpr tail
  obtain ⟨path, frame⟩ := update_replays (updateEntry call.view) front.grants (fun _ => grants) copy
    stage.pc stage.text stage.running
  have ready : updateReady call.updateTailSite (call.lengthWord.toNat % 128) =
      updateReady call.updateTailSite (call.message.bytes.size % 128) :=
    congrArg (fun n => updateReady call.updateTailSite (n % 128)) length
  exact ⟨stage.path.trans path, ready ▸ frame⟩

private theorem updateKeepsOutput {base : Word} (call : Invocation base) :
    (updateEntry call.view).readReg64 .x20 = call.view.readReg64 .x1 := by
  let s := call.view
  have stage := initStages call
  have frame := seedFrame_enter .wrapper s stage.frame
  have copied (t : Arm64.State) :
      (runDecoded [initBranch] (runDecoded wrapperInitArgs t)).readReg64 .x20 = t.readReg64 .x1 := by
    simp (config := {decide := true}) [initBranch, updateBranch, wrapperInitArgs, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write]
  have held := (Crypto.SHA512.ARM64.arm_frame (initEntry s)).regs 20 (by decide)
  have args (t : Arm64.State) :
      (runDecoded [updateBranch] (runDecoded wrapperUpdateArgs t)).readReg64 .x20 = t.readReg64 .x20 := by
    simp (config := {decide := true}) [initBranch, updateBranch, wrapperUpdateArgs, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write]
  exact (args (initialized s)).trans (held.trans ((copied (wrapperSaved s)).trans frame.second))

private theorem updateLink {base : Word} (call : Invocation base) :
    (updateEntry call.view).readReg64 .lr = base + 60#64 := by
  have affine (t : Arm64.State) : (runDecoded [updateBranch] t).readReg64 .lr = (runDecoded [updateBranch] t).pc - 100#64 := by
    change t.pc + 4#64 = t.pc + 104#64 - 100#64
    rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have shape : (updateEntry call.view).readReg64 .lr = (updateEntry call.view).pc - 100#64 :=
    affine (updateSite call.view)
  rw [shape, (ordinaryUpdateStage call).pc, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem branchArguments (s : Arm64.State) :
    let t := runDecoded [finalBranch] (runDecoded wrapperFinalArgs s)
    t.pc = s.pc + 404#64 ∧ t.sp = s.sp ∧ t.readReg64 .lr = s.pc + 12#64 ∧
      t.readReg64 .x0 = s.sp ∧ t.readReg64 .x1 = s.readReg64 .x20 ∧ t.mem = s.mem ∧ t.status = s.status := by
  simp (config := {decide := true}) [finalBranch, wrapperFinalArgs, runDecoded,
    Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.State.readReg64, Arm64.State.readReg,
    Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

structure OrdinaryFinalSite (base : Word) (call : Invocation base) : Prop where
  path : LinkedPath call.view call.finalEntryState
  pc : call.finalEntryState.pc = base + 464#64
  running : call.finalEntryState.status = .Running
  stack : call.finalEntryState.sp = call.view.sp - 304#64
  link : call.finalEntryState.readReg64 .lr = base + 72#64
  buffer : call.finalEntryState.readReg64 .x0 = call.view.sp - 304#64
  output : call.finalEntryState.readReg64 .x1 = call.view.readReg64 .x1
  memory : call.finalEntryState.mem = call.updatedState.mem
  text : (final (base + 464#64)).CodeLoaded call.finalEntryState.mem
  frame : SeedFrameGrants call.finalEntryState

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem ordinaryFinalSite {base : Word} (call : Invocation base) : OrdinaryFinalSite base call := by
  let s := call.view
  let updated := call.updatedState
  let entry := call.finalEntryState
  have stage := ordinaryUpdateStage call
  obtain ⟨first, restored⟩ := ordinaryUpdate_replays call
  have back : updated.pc = base + 60#64 := restored.returns.trans (updateLink call)
  have wrapperFit (a : Word) : 0 + (wrapper a).code.length ≤ 2352 := by
    change 0 + (wrapper 0#64).code.length ≤ 2352
    decide +kernel
  have finalFit (a : Word) : 464 + (final a).code.length ≤ 2352 := by
    change 464 + (final 0#64).code.length ≤ 2352
    decide +kernel
  have wrapperText := call.codeSlice (wrapper base) 0 (by change base = base + 0#64; simp)
    (wrapperFit _) call.caller.image.wrapper
  have finalText := call.codeSlice (final (base + 464#64)) 464 rfl (finalFit _) call.caller.image.final
  obtain ⟨e, updateNative⟩ := first
  have argsAlive := (argumentViews updated).2.2.trans (restored.status.trans stage.running)
  have args := FinalReplay.fragment wrapper_final_args back (updateNative.keepsCode wrapperText) argsAlive
  have site : (arbitraryFinalSite s call.lengthWord).pc = base + 68#64 := stepPosition _ _ _
    (argumentViews updated).2.1 back
  have branch := checked_branch (off := 68) (by decide) site wrapper_calls.2.2
    (args.keepCode (updateNative.keepsCode wrapperText)) argsAlive
  obtain ⟨_, _, prep, forms⟩ := args
  have path := (show LinkedPath s updated from ⟨e, updateNative⟩).trans
    ((LinkedPath.from prep (linkLocal forms)).trans (LinkedPath.from branch (by decide +kernel)))
  obtain ⟨events, native⟩ := path
  have view := branchArguments updated
  have stack : entry.sp = s.sp - 304#64 := view.2.1.trans (restored.stack.trans stage.stack)
  have capacity : 1056 ≤ s.sp.toNat := call.caller.stackSpace
  have align : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp call.caller.stackAligned
  have frameBottom : entry.sp - 96#64 = s.sp - 400#64 := by rw [stack, BitVec.sub_sub]; rfl
  have frame : SeedFrameGrants entry := by
    constructor
    · change (entry.sp &&& 15#64 == 0#64) = true
      rw [stack]
      exact beq_iff_eq.mpr (subAligned s.sp 304 (by omega) (by decide) align)
    · rw [frameBottom]
      exact subAligned s.sp 400 (by omega) (by decide) align
    · intro i
      rw [frameBottom, frameAddress s 400 (by decide), BitVec.add_assoc,
        ← show BitVec.ofNat 64 656 = 656#64 from rfl, ← BitVec.ofNat_add]
      exact native.keepsWritable _ 8 (call.spanWrite _ call.caller.memory.frameValid (fun _ h => .inr h) _ 8
        (by change 656 + 8 * i.val + 8 ≤ 1056; have := i.isLt; omega))
  have output := (restored.registers ⟨3, by decide⟩).trans (updateKeepsOutput call)
  refine ⟨⟨events, native⟩, ?_, view.2.2.2.2.2.2.trans (restored.status.trans stage.running), stack, ?_,
    view.2.2.2.1.trans (restored.stack.trans stage.stack), view.2.2.2.2.1.trans output, view.2.2.2.2.2.1,
    native.keepsCode finalText, frame⟩
  · rw [show entry.pc = _ from view.1, back, BitVec.add_assoc]
    rfl
  · rw [show entry.readReg64 .lr = _ from view.2.2.1, back, BitVec.add_assoc]
    rfl

end Crypto.SHA512Blocks.ARM64.Caller
