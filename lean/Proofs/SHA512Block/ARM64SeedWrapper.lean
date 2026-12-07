import Proofs.SHA512Block.ARM64SeedFinalReference
import Proofs.SHA512Block.ARM64SeedWrapperPath

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine)
open Crypto.Reference.SHA512Block (Word)

def wrapperInitEntry (s : Arm64.State) := wrapperCallee .init (wrapperInitSite s)
def wrapperInitialized (s : Arm64.State) := Crypto.SHA512.ARM64.armRun (wrapperInitEntry s)
def wrapperUpdateSite (s : Arm64.State) := runDecoded wrapperUpdateArgs (wrapperInitialized s)
def wrapperUpdateEntry (s : Arm64.State) := wrapperCallee .update (wrapperUpdateSite s)
def wrapperUpdated (s : Arm64.State) := updateReturned (wrapperUpdateEntry s)
def wrapperFinalSite (s : Arm64.State) := runDecoded wrapperFinalArgs (wrapperUpdated s)
def wrapperFinalEntry (s : Arm64.State) := wrapperCallee .finalize (wrapperFinalSite s)
def wrapperFinalized (s : Arm64.State) := seedFinalReturned (wrapperFinalEntry s)
def wrapperReturning (s : Arm64.State) := runDecoded seedStatusZero (wrapperFinalized s)
def wrapperReturned (s : Arm64.State) := runDecoded SeedRoutine.wrapper.restore (wrapperReturning s)

theorem nextArguments_control (s : Arm64.State) :
    ((runDecoded wrapperUpdateArgs s).pc = s.pc + 8#64 ∧ (runDecoded wrapperUpdateArgs s).status = s.status) ∧
    ((runDecoded wrapperFinalArgs s).pc = s.pc + 8#64 ∧ (runDecoded wrapperFinalArgs s).status = s.status) := by
  simp (config := {decide := true}) [wrapperUpdateArgs, wrapperFinalArgs, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

structure WrapperPlacement (base : Word) (s : Arm64.State) : Prop where
  entryFrame : SeedFrameGrants s
  init : Crypto.SHA512.ARM64.Operands (wrapperInitEntry s)
  initText : (seedInitProgram (base + 112#64)).CodeLoaded (wrapperInitEntry s).mem
  afterInitText : (seedWrapperProgram base).CodeLoaded (wrapperInitialized s).mem
  update : SeedUpdatePlacement (wrapperUpdateEntry s)
  updateText : (SeedRoutine.update.image (base + 160#64)).CodeLoaded (wrapperUpdateEntry s).mem
  afterUpdateText : (seedWrapperProgram base).CodeLoaded (wrapperUpdated s).mem
  finalize : SeedFinalPlacement (base + 384#64) (wrapperFinalEntry s)
  finalText : (seedFinalProgram (base + 384#64)).CodeLoaded (wrapperFinalEntry s).mem
  afterFinalText : (seedWrapperProgram base).CodeLoaded (wrapperFinalized s).mem
  finalFrame : SeedFrameReturn .wrapper s (wrapperReturning s)

def WrapperBranch (base : Word) (call : WrapperCall) (s out : Arm64.State) : Prop :=
  Replay (seedWrapperProgram base) s [call.branch] [instructionObservation call.branch s] out

structure SeedWrapperPath (base : Word) (s : Arm64.State) : Prop where
  start : WrapperPath base s (wrapperInitSite s)
  callInit : WrapperBranch base .init (wrapperInitSite s) (wrapperInitEntry s)
  init : ∃ es, Replay (seedInitProgram (base + 112#64)) (wrapperInitEntry s)
    Crypto.SHA512.ARM64Ops es (wrapperInitialized s)
  prepareUpdate : WrapperPath base (wrapperInitialized s) (wrapperUpdateSite s)
  callUpdate : WrapperBranch base .update (wrapperUpdateSite s) (wrapperUpdateEntry s)
  update : UpdatePath (base + 160#64) (wrapperUpdateEntry s) (wrapperUpdated s)
  prepareFinal : WrapperPath base (wrapperUpdated s) (wrapperFinalSite s)
  callFinal : WrapperBranch base .finalize (wrapperFinalSite s) (wrapperFinalEntry s)
  finalize : SeedFinalPath (base + 384#64) (wrapperFinalEntry s)
  finish : WrapperPath base (wrapperFinalized s) (wrapperReturned s)
  abi : SeedFrameRestored s (wrapperReturning s) (wrapperReturned s)

private theorem zeroPC (t : Arm64.State) : (runDecoded seedStatusZero t).pc = t.pc + 4#64 := rfl

attribute [local irreducible] runDecoded

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem seedWrapper_replays (base : Word) (s : Arm64.State) (placement : WrapperPlacement base s)
    (entry : s.pc = base) (code : (seedWrapperProgram base).CodeLoaded s.mem)
    (live : s.status = .Running) : SeedWrapperPath base s := by
  obtain ⟨first, site, ready⟩ := wrapperStart_replays base s placement.entryFrame entry code live
  obtain ⟨bl1, init⟩ := wrapperCall_replays .init base (wrapperInitSite s) site (first.keepCode code) ready
  have initLive := init.status.trans ready
  have initPath := seedInit_replays (base + 112#64) (wrapperInitEntry s) placement.init init.entry placement.initText initLive
  have initValue := Crypto.SHA512.ARM64.arm_effect (wrapperInitEntry s) placement.init
  have back1 : (wrapperInitialized s).pc = base + 48#64 := initValue.2.2.1.trans init.link
  have next1 := nextArguments_control (wrapperInitialized s)
  have live1 : (wrapperUpdateSite s).status = .Running := next1.1.2.trans (initValue.2.2.2.2.trans initLive)
  have prep1 := WrapperPath.fragment wrapperArgs_decodes.2.1 back1 placement.afterInitText live1
  have site2 : (wrapperUpdateSite s).pc = base + 56#64 := by
    rw [show (wrapperUpdateSite s).pc = _ from next1.1.1, back1, BitVec.add_assoc]
    rfl
  obtain ⟨bl2, update⟩ := wrapperCall_replays .update base (wrapperUpdateSite s) site2
    (prep1.keepCode placement.afterInitText) live1
  have updatePath := seedUpdate_replays (base + 160#64) (wrapperUpdateEntry s) placement.update update.entry
    placement.updateText (update.status.trans live1)
  have updateABI := seedFrame_leave .update (wrapperUpdateEntry s) _ placement.update.epilogue
  have back2 : (wrapperUpdated s).pc = base + 60#64 := updateABI.returns.trans update.link
  have next2 := nextArguments_control (wrapperUpdated s)
  have live2 : (wrapperFinalSite s).status = .Running := next2.2.2.trans (updateABI.status.trans (update.status.trans live1))
  have prep2 := WrapperPath.fragment wrapperArgs_decodes.2.2.1 back2 placement.afterUpdateText live2
  have site3 : (wrapperFinalSite s).pc = base + 68#64 := by
    rw [show (wrapperFinalSite s).pc = _ from next2.2.1, back2, BitVec.add_assoc]
    rfl
  obtain ⟨bl3, final⟩ := wrapperCall_replays .finalize base (wrapperFinalSite s) site3
    (prep2.keepCode placement.afterUpdateText) live2
  have finalPath := seedFinal_replays (base + 384#64) (wrapperFinalEntry s) placement.finalize final.entry
    placement.finalText (final.status.trans live2)
  have back3 : (wrapperFinalized s).pc = base + 72#64 := finalPath.abi.returns.trans final.link
  have returned := seedFrame_leave .wrapper s _ placement.finalFrame
  have post := WrapperPath.fragment wrapperArgs_decodes.2.2.2 back3 placement.afterFinalText
    (placement.finalFrame.status.trans live)
  have epiloguePC : (wrapperReturning s).pc = base + 76#64 := by
    rw [show (wrapperReturning s).pc = _ from zeroPC (wrapperFinalized s), back3, BitVec.add_assoc]
    rfl
  have tail := WrapperPath.fragment (seedFrames_decodes .wrapper).2 epiloguePC
    (post.keepCode placement.afterFinalText) (returned.status.trans live)
  exact ⟨first, bl1, initPath, prep1, bl2, updatePath, prep2, bl3, finalPath, post.trans tail, returned⟩

end Crypto.SHA512Block.ARM64
