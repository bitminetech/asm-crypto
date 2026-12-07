import Proofs.SHA512Blocks.ARM64SeedUpdate
import Proofs.SHA512Blocks.ARM64SeedFinalization
import Proofs.SHA512Block.ARM64SeedWrapperPath

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine)
open Crypto.Reference.SHA512Block (Word initial hashSeed)
open Crypto.SHA512Block.ARM64

private abbrev bytes := Crypto.SHA512CallerRebindImage.ARM64.entry

def initBranch : Arm64.Instr := .bl 68#64
def updateBranch : Arm64.Instr := .bl 104#64
def finalBranch : Arm64.Instr := .bl 396#64

def initEntry (s : Arm64.State) := runDecoded [initBranch] (wrapperInitSite s)
def initialized (s : Arm64.State) := Crypto.SHA512.ARM64.armRun (initEntry s)
def updateSite (s : Arm64.State) := runDecoded wrapperUpdateArgs (initialized s)
def updateEntry (s : Arm64.State) := runDecoded [updateBranch] (updateSite s)
def updated (s : Arm64.State) := updateDone (updateEntry s)
def finalSite (s : Arm64.State) := runDecoded wrapperFinalArgs (updated s)
def finalEntry (s : Arm64.State) := runDecoded [finalBranch] (finalSite s)
def finalized (s : Arm64.State) := returnedSeed (finalEntry s)
def wrapperClosing (s : Arm64.State) := finalReturning (finalized s)
def wrapperDone (s : Arm64.State) := runDecoded SeedRoutine.wrapper.restore (wrapperClosing s)

theorem wrapper_save : checkStraightLine wrapper 0 SeedRoutine.wrapper.save = true := by decide +kernel
theorem wrapper_init_args : checkStraightLine wrapper 32 wrapperInitArgs = true := by decide +kernel
theorem wrapper_update_args : checkStraightLine wrapper 48 wrapperUpdateArgs = true := by decide +kernel
theorem wrapper_final_args : checkStraightLine wrapper 60 wrapperFinalArgs = true := by decide +kernel
theorem wrapper_status : checkStraightLine wrapper 72 seedStatusZero = true := by decide +kernel
theorem wrapper_restore : checkStraightLine wrapper 76 SeedRoutine.wrapper.restore = true := by decide +kernel

theorem argumentViews (s : Arm64.State) :
    ((runDecoded wrapperUpdateArgs s).pc = s.pc + 8#64 ∧ (runDecoded wrapperUpdateArgs s).status = s.status) ∧
    ((runDecoded wrapperFinalArgs s).pc = s.pc + 8#64 ∧ (runDecoded wrapperFinalArgs s).status = s.status) := by
  simp (config := {decide := true}) [wrapperUpdateArgs, wrapperFinalArgs, runDecoded, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

structure FixedWrapperPlacement (base : Word) (s : Arm64.State) : Prop where
  entryFrame : SeedFrameGrants s
  init : Crypto.SHA512.ARM64.Operands (initEntry s)
  initText : (seedInitProgram (base + 112#64)).CodeLoaded (initEntry s).mem
  afterInitText : (wrapper base).CodeLoaded (initialized s).mem
  update : UpdateFixedPlacement (updateEntry s)
  updateText : (Caller.update (base + 160#64)).CodeLoaded (updateEntry s).mem
  afterUpdateText : (wrapper base).CodeLoaded (updated s).mem
  final : FixedFinalPlacement (base + 464#64) (finalEntry s)
  finalText : (Caller.final (base + 464#64)).CodeLoaded (finalEntry s).mem
  afterFinalText : (wrapper base).CodeLoaded (finalized s).mem
  finalFrame : SeedFrameReturn .wrapper s (wrapperClosing s)

abbrev Dispatch (base : Word) (branch : Arm64.Instr) (s out : Arm64.State) :=
  Replay (wrapper base) s [branch] [instructionObservation branch s] out

structure FixedWrapperPath (base : Word) (s : Arm64.State) : Prop where
  start : FinalReplay bytes base s (wrapperInitSite s)
  callInit : Dispatch base initBranch (wrapperInitSite s) (initEntry s)
  init : ∃ es, Replay (seedInitProgram (base + 112#64)) (initEntry s) Crypto.SHA512.ARM64Ops es (initialized s)
  prepareUpdate : FinalReplay bytes base (initialized s) (updateSite s)
  callUpdate : Dispatch base updateBranch (updateSite s) (updateEntry s)
  update : FinalReplay Crypto.SHA512CallerRebindImage.ARM64.update (base + 160#64) (updateEntry s) (updated s)
  prepareFinal : FinalReplay bytes base (updated s) (finalSite s)
  callFinal : Dispatch base finalBranch (finalSite s) (finalEntry s)
  finalPC : (finalEntry s).pc = base + 464#64
  finalize : FixedFinalPath (base + 464#64) (finalEntry s)
  finish : FinalReplay bytes base (finalized s) (wrapperDone s)
  abi : SeedFrameRestored s (wrapperClosing s) (wrapperDone s)

theorem stepPosition {s t : Arm64.State} (delta off : Word) (base : Word)
    (found : t.pc = s.pc + delta) (pc : s.pc = base + off) : t.pc = base + (off + delta) := by
  rw [found, pc, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem fixedWrapper_replays {base : Word} (s : Arm64.State) (inv : FixedWrapperPlacement base s)
    (entry : s.pc = base) (loaded : (wrapper base).CodeLoaded s.mem)
    (live : s.status = .Running) : FixedWrapperPath base s := by
  have save := seedFrame_enter .wrapper s inv.entryFrame
  have prefixCode := FinalReplay.fragment wrapper_save (by simpa using entry) loaded (save.status.trans live)
  have prefixPC := (wrapperSaved_pc s inv.entryFrame).trans (congrArg (· + 32#64) entry)
  have initArgs := wrapperInitArgs_control (wrapperSaved s)
  have initArgLive := initArgs.2.trans (save.status.trans live)
  have start := prefixCode.trans (FinalReplay.fragment wrapper_init_args prefixPC (prefixCode.keepCode loaded) initArgLive)
  have initSitePC : (wrapperInitSite s).pc = base + 44#64 := stepPosition _ _ _ initArgs.1 prefixPC
  have initStep := checked_branch (off := 44) (by decide) initSitePC wrapper_calls.1 (start.keepCode loaded) initArgLive
  have initJump := branch_effect (wrapperInitSite s) 68#64
  have initPC : (initEntry s).pc = base + 112#64 := stepPosition _ _ _ initJump.target initSitePC
  have initLive := initJump.status.trans initArgLive
  have init := seedInit_replays (base + 112#64) (initEntry s) inv.init initPC inv.initText initLive
  have initState := Crypto.SHA512.ARM64.arm_effect (initEntry s) inv.init
  have backInit : (initialized s).pc = base + 48#64 :=
    initState.2.2.1.trans (by rw [show (initEntry s).readReg64 .lr = _ from initJump.link, initSitePC, BitVec.add_assoc]; rfl)
  have updateArgs := (argumentViews (initialized s)).1
  have updateSiteLive := updateArgs.2.trans (initState.2.2.2.2.trans initLive)
  have updatePrep := FinalReplay.fragment wrapper_update_args backInit inv.afterInitText updateSiteLive
  have updateSitePC : (updateSite s).pc = base + 56#64 := stepPosition _ _ _ updateArgs.1 backInit
  have updateJump := branch_effect (updateSite s) 104#64
  have updateStep := checked_branch (off := 56) (by decide) updateSitePC wrapper_calls.2.1
    (updatePrep.keepCode inv.afterInitText) updateSiteLive
  have updatePC : (updateEntry s).pc = base + 160#64 := stepPosition _ _ _ updateJump.target updateSitePC
  have updateLive := updateJump.status.trans updateSiteLive
  obtain ⟨updatePath, updateFrame⟩ := fixedUpdate_replays (updateEntry s) inv.update updatePC inv.updateText updateLive
  have backUpdate : (updated s).pc = base + 60#64 :=
    updateFrame.returns.trans (by rw [show (updateEntry s).readReg64 .lr = _ from updateJump.link, updateSitePC, BitVec.add_assoc]; rfl)
  have finalArgs := (argumentViews (updated s)).2
  have finalSiteLive := finalArgs.2.trans (updateFrame.status.trans updateLive)
  have finalPrep := FinalReplay.fragment wrapper_final_args backUpdate inv.afterUpdateText finalSiteLive
  have finalSitePC : (finalSite s).pc = base + 68#64 := stepPosition _ _ _ finalArgs.1 backUpdate
  have finalJump := branch_effect (finalSite s) 396#64
  have finalStep := checked_branch (off := 68) (by decide) finalSitePC wrapper_calls.2.2
    (finalPrep.keepCode inv.afterUpdateText) finalSiteLive
  have finalPC : (finalEntry s).pc = base + 464#64 := stepPosition _ _ _ finalJump.target finalSitePC
  have finalPath := fixedFinal_replays (finalEntry s) finalPC (finalJump.status.trans finalSiteLive) inv.finalText inv.final
  have backFinal : (finalized s).pc = base + 72#64 :=
    finalPath.restores.returns.trans (by rw [show (finalEntry s).readReg64 .lr = _ from finalJump.link, finalSitePC, BitVec.add_assoc]; rfl)
  have returned := seedFrame_leave .wrapper s _ inv.finalFrame
  have closing := FinalReplay.fragment wrapper_status backFinal inv.afterFinalText (inv.finalFrame.status.trans live)
  have closingPC : (wrapperClosing s).pc = base + 76#64 :=
    stepPosition 4#64 72#64 base (show (wrapperClosing s).pc = (finalized s).pc + 4#64 from rfl) backFinal
  have tail := FinalReplay.fragment wrapper_restore closingPC (closing.keepCode inv.afterFinalText) (returned.status.trans live)
  exact ⟨start, initStep, init, updatePrep, updateStep, updatePath, finalPrep, finalStep, finalPC, finalPath, closing.trans tail, returned⟩

private theorem wrapperClose_memory (s : Arm64.State) : (finalReturning s).mem = s.mem := rfl

attribute [local irreducible] runDecoded returnedSeed updateDone

set_option maxRecDepth 8192 in
theorem fixedWrapper_reference {base : Word} (s : Arm64.State) (seed : Vector UInt8 32)
    (inv : FixedWrapperPlacement base s) (entry : s.pc = base) (code : (wrapper base).CodeLoaded s.mem)
    (live : s.status = .Running)
    (copied : ∀ i : Fin 32, (finalStarted (finalEntry s)).mem.read8
      ((finalStarted (finalEntry s)).readReg64 .x21 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec)
    (iv : inputHash (shortEntry (preparedSeed (finalEntry s))) = initial)
    (target : (finalEntry s).readReg64 .x1 = s.readReg64 .x1) (i : Fin 64) :
    (wrapperDone s).mem.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val) = (hashSeed seed)[i.val].toBitVec := by
  have path := fixedWrapper_replays s inv entry code live
  have liveIn : (finalEntry s).status = .Running := path.callFinal.done_running
  have ref := fixedFinal_reference (finalEntry s) seed inv.final path.finalPC liveIn inv.finalText copied iv i
  have memory : (wrapperDone s).mem = (finalized s).mem := path.abi.memory.trans (wrapperClose_memory _)
  exact (congrArg (fun (m : Arm64.Memory) => m.read8 (s.readReg64 .x1 + BitVec.ofNat 64 i.val)) memory).trans
    ((congrArg (fun (p : Word) => (finalized s).mem.read8 (p + BitVec.ofNat 64 i.val)) target.symm).trans ref)

end Crypto.SHA512Blocks.ARM64.Caller
