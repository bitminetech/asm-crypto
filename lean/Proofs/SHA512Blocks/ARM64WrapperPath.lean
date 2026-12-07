import Proofs.SHA512Blocks.ARM64SeedWrapper
import Proofs.SHA512Blocks.ARM64FinalPath

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.ARM64 (LinkedPath)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64

private abbrev bytes := Crypto.SHA512CallerRebindImage.ARM64.entry

def arbitraryUpdated (s : Arm64.State) (length : Word) :=
  updateReturned (afterBlocks (updateEntry s)) (length.toNat % 128)
def arbitraryFinalSite (s : Arm64.State) (length : Word) := runDecoded wrapperFinalArgs (arbitraryUpdated s length)
def arbitraryFinalEntry (s : Arm64.State) (length : Word) := runDecoded [finalBranch] (arbitraryFinalSite s length)
def arbitraryFinalized (s : Arm64.State) (length : Word) := finalDone (arbitraryFinalEntry s length) length
def arbitraryClosing (s : Arm64.State) (length : Word) := finalReturning (arbitraryFinalized s length)
def arbitraryDone (s : Arm64.State) (length : Word) := runDecoded SeedRoutine.wrapper.restore (arbitraryClosing s length)

structure WrapperPlacement (base : Word) (s : Arm64.State) (length : Word) : Prop where
  entryFrame : SeedFrameGrants s
  init : Crypto.SHA512.ARM64.Operands (initEntry s)
  initText : (seedInitProgram (base + 112#64)).CodeLoaded (initEntry s).mem
  afterInitText : (wrapper base).CodeLoaded (initialized s).mem
  update : UpdatePreludeGrants (updateEntry s) length
  blocks : (updateGate (updateEntry s)).readReg64 .x2 ≠ 0#64 → BlockDispatchGrants (base + 160#64) (updateEntry s)
  copy : UpdateTailGrants (updateEntry s) (afterBlocks (updateEntry s)) (length.toNat % 128)
  updateText : (Caller.update (base + 160#64)).CodeLoaded (updateEntry s).mem
  afterUpdateText : (wrapper base).CodeLoaded (arbitraryUpdated s length).mem
  final : FinalPlacement (arbitraryFinalEntry s length) length
  finalText : (Caller.final (base + 464#64)).CodeLoaded (arbitraryFinalEntry s length).mem
  afterFinalText : (wrapper base).CodeLoaded (arbitraryFinalized s length).mem
  finalFrame : SeedFrameReturn .wrapper s (arbitraryClosing s length)

structure WrapperPath (base : Word) (s : Arm64.State) (length : Word) : Prop where
  start : FinalReplay bytes base s (wrapperInitSite s)
  callInit : Dispatch base initBranch (wrapperInitSite s) (initEntry s)
  init : ∃ es, Replay (seedInitProgram (base + 112#64)) (initEntry s) Crypto.SHA512.ARM64Ops es (initialized s)
  prepareUpdate : FinalReplay bytes base (initialized s) (updateSite s)
  callUpdate : Dispatch base updateBranch (updateSite s) (updateEntry s)
  update : LinkedPath (updateEntry s) (arbitraryUpdated s length)
  prepareFinal : FinalReplay bytes base (arbitraryUpdated s length) (arbitraryFinalSite s length)
  callFinal : Dispatch base finalBranch (arbitraryFinalSite s length) (arbitraryFinalEntry s length)
  finalize : LinkedPath (arbitraryFinalEntry s length) (arbitraryFinalized s length)
  finish : FinalReplay bytes base (arbitraryFinalized s length) (arbitraryDone s length)
  abi : SeedFrameRestored s (arbitraryClosing s length) (arbitraryDone s length)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem wrapper_replays {base length : Word} (s : Arm64.State) (inv : WrapperPlacement base s length)
    (entry : s.pc = base) (loaded : (wrapper base).CodeLoaded s.mem)
    (live : s.status = .Running) : WrapperPath base s length := by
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
  obtain ⟨updatePath, updateFrame⟩ := update_replays (updateEntry s) inv.update inv.blocks inv.copy
    updatePC inv.updateText updateLive
  have backUpdate : (arbitraryUpdated s length).pc = base + 60#64 :=
    updateFrame.returns.trans (by rw [show (updateEntry s).readReg64 .lr = _ from updateJump.link, updateSitePC, BitVec.add_assoc]; rfl)
  have finalArgs := (argumentViews (arbitraryUpdated s length)).2
  have finalSiteLive := finalArgs.2.trans (updateFrame.status.trans updateLive)
  have finalPrep := FinalReplay.fragment wrapper_final_args backUpdate inv.afterUpdateText finalSiteLive
  have finalSitePC : (arbitraryFinalSite s length).pc = base + 68#64 := stepPosition _ _ _ finalArgs.1 backUpdate
  have finalJump := branch_effect (arbitraryFinalSite s length) 396#64
  have finalStep := checked_branch (off := 68) (by decide) finalSitePC wrapper_calls.2.2
    (finalPrep.keepCode inv.afterUpdateText) finalSiteLive
  have finalPC : (arbitraryFinalEntry s length).pc = base + 464#64 := stepPosition _ _ _ finalJump.target finalSitePC
  obtain ⟨finalPath, finalFrame⟩ := final_replays (arbitraryFinalEntry s length) inv.final finalPC
    inv.finalText (finalJump.status.trans finalSiteLive)
  have backFinal : (arbitraryFinalized s length).pc = base + 72#64 :=
    finalFrame.returns.trans (by rw [show (arbitraryFinalEntry s length).readReg64 .lr = _ from finalJump.link, finalSitePC, BitVec.add_assoc]; rfl)
  have returned := seedFrame_leave .wrapper s _ inv.finalFrame
  have closing := FinalReplay.fragment wrapper_status backFinal inv.afterFinalText (inv.finalFrame.status.trans live)
  have closingPC : (arbitraryClosing s length).pc = base + 76#64 :=
    stepPosition 4#64 72#64 base (show (arbitraryClosing s length).pc = (arbitraryFinalized s length).pc + 4#64 from rfl) backFinal
  have tail := FinalReplay.fragment wrapper_restore closingPC (closing.keepCode inv.afterFinalText) (returned.status.trans live)
  exact ⟨start, initStep, init, updatePrep, updateStep, updatePath, finalPrep, finalStep, finalPath, closing.trans tail, returned⟩

private theorem localPath {image : List (Array UInt8)} {base : Word} {a b : Arm64.State}
    (path : FinalReplay image base a b) : LinkedPath a b := by
  obtain ⟨_, _, replay, forms⟩ := path
  exact LinkedPath.from replay (linkLocal forms)

theorem WrapperPath.linked {base length : Word} {s : Arm64.State} (path : WrapperPath base s length) :
    LinkedPath s (arbitraryDone s length) := by
  have entry := (localPath path.start).trans (LinkedPath.from path.callInit (by decide +kernel))
  obtain ⟨_, initial⟩ := path.init
  have initialized := entry.trans (LinkedPath.from initial (by decide +kernel))
  have update := (localPath path.prepareUpdate).trans
    ((LinkedPath.from path.callUpdate (by decide +kernel)).trans path.update)
  have final := (localPath path.prepareFinal).trans
    ((LinkedPath.from path.callFinal (by decide +kernel)).trans path.finalize)
  exact ((initialized.trans update).trans final).trans (localPath path.finish)

end Crypto.SHA512Blocks.ARM64.Caller
