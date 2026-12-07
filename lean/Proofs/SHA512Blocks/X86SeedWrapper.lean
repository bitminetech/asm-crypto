import Proofs.SHA512Blocks.X86SeedFinalization
import Proofs.SHA512Blocks.X86SeedUpdate
import Proofs.SHA512Block.X86WrapperInstructions
import Proofs.SHA512.X86Replay

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (LeafGrants)
open Crypto.SHA512Block.X86_64 (wrapperSetup updateArgs finalArgs wrapperRestore seedDecode seedCall
  SeedCallPlacement MachineSeedCallView MachineSeedPath MachineSeedAccess machineSeedCall_replays)
open Crypto.X86_64.FieldReplay (decodeAt loaded)
open Crypto.SHA512CallerRebindImage.X86_64 (entry init)

def initSite (s : Cpu) := run wrapperSetup s
def initEntry (s : Cpu) := step (seedCall 49#64) (initSite s)
def initialized (s : Cpu) := Crypto.SHA512.X86_64.x86Run (initEntry s)
def updateSite (s : Cpu) := run updateArgs (initialized s)
def updateEntry (s : Cpu) := step (seedCall 134#64) (updateSite s)
def finalSite (s : Cpu) := run finalArgs (updated (updateEntry s))
def finalEntry (s : Cpu) := step (seedCall 443#64) (finalSite s)
def finalized (s : Cpu) := seedReturned (finalEntry s)
def wrapperDone (s : Cpu) := run wrapperRestore (finalized s)

set_option maxRecDepth 8192 in
theorem wrapperFragments :
    init = Crypto.SHA512.X86Code ∧
      (entry.take 10).mapM seedDecode = some wrapperSetup ∧
      (entry.drop 11 |>.take 2).mapM seedDecode = some updateArgs ∧
      (entry.drop 14 |>.take 2).mapM seedDecode = some finalArgs ∧
      (entry.drop 17).mapM seedDecode = some wrapperRestore := by decide +kernel

theorem wrapperDispatches :
    decodeAt seedDecode entry 26 = some (seedCall 49#64) ∧
      decodeAt seedDecode entry 37 = some (seedCall 134#64) ∧
      decodeAt seedDecode entry 48 = some (seedCall 443#64) := by decide +kernel

abbrev WrapperPath := MachineSeedPath seedDecode entry
abbrev WrapperAccess := MachineSeedAccess seedDecode entry

structure FixedWrapperPlacement (base : Val) (rights : Authority) (s : Cpu) where
  setup : WrapperAccess base rights s wrapperSetup
  callInit : SeedCallPlacement entry base rights (initSite s) 26 49#64
  initLive : (initEntry s).ms = none
  initText : loaded init (base + 80#64) (initEntry s)
  initGrants : LeafGrants Crypto.SHA512.X86_64.leaf (base + 80#64) rights
    (Crypto.SHA512.X86_64.leafEntry (initEntry s))
  wx : ∀ p, rights.executable p → ¬rights.writable p
  prepareUpdate : WrapperAccess base rights (initialized s) updateArgs
  callUpdate : SeedCallPlacement entry base rights (updateSite s) 37 134#64
  update : FixedUpdatePlacement (base + 176#64) rights (updateEntry s)
  prepareFinal : WrapperAccess base rights (updated (updateEntry s)) finalArgs
  callFinal : SeedCallPlacement entry base rights (finalSite s) 48 443#64
  finalize : FixedFinalPlacement (base + 496#64) rights (finalEntry s)
  ret : WrapperAccess base rights (finalized s) wrapperRestore

structure FixedWrapperPath (base : Val) (rights : Authority) (s : Cpu) : Prop where
  setup : WrapperPath base rights s (initSite s)
  callInit : MachineSeedCallView seedDecode entry base rights (initSite s) (initEntry s) 49#64
  init : ∃ events, Crypto.Poly1305.X86_64.Replay init (base + 80#64) rights
    (initEntry s) Crypto.SHA512.x86Ops events (initialized s)
  prepareUpdate : WrapperPath base rights (initialized s) (updateSite s)
  callUpdate : MachineSeedCallView seedDecode entry base rights (updateSite s) (updateEntry s) 134#64
  update : RepairedUpdatePath (base + 176#64) rights (updateEntry s) (updated (updateEntry s))
  prepareFinal : WrapperPath base rights (updated (updateEntry s)) (finalSite s)
  callFinal : MachineSeedCallView seedDecode entry base rights (finalSite s) (finalEntry s) 443#64
  finalize : FixedFinalPath (base + 496#64) rights (finalEntry s)
  ret : WrapperPath base rights (finalized s) (wrapperDone s)

set_option maxRecDepth 8192 in
theorem fixedWrapper_replays {base : Val} {rights : Authority} {s : Cpu}
    (inv : FixedWrapperPlacement base rights s) : FixedWrapperPath base rights s := by
  have setup := MachineSeedPath.fragment inv.setup
  have initCall := machineSeedCall_replays seedDecode entry base rights (initSite s) 26 49#64
    (by decide) wrapperDispatches.1 inv.callInit
  have initPC : (initEntry s).rip = base + 80#64 := by
    rw [show (initEntry s).rip = _ from initCall.pc, inv.callInit.site, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have initLoaded : loaded Crypto.SHA512.X86Code (base + 80#64) (initEntry s) :=
    wrapperFragments.1 ▸ inv.initText
  have initPath := Crypto.SHA512.X86_64.path initPC inv.initLive initLoaded inv.initGrants inv.wx
  have updatePrep := MachineSeedPath.fragment inv.prepareUpdate
  have updateCall := machineSeedCall_replays seedDecode entry base rights (updateSite s) 37 134#64
    (by decide) wrapperDispatches.2.1 inv.callUpdate
  have updatePath := fixedUpdate_replays inv.update
  have finalPrep := MachineSeedPath.fragment inv.prepareFinal
  have finalCall := machineSeedCall_replays seedDecode entry base rights (finalSite s) 48 443#64
    (by decide) wrapperDispatches.2.2 inv.callFinal
  have finalPath := fixedFinal_replays inv.finalize
  exact ⟨setup, initCall, wrapperFragments.1.symm ▸ initPath, updatePrep, updateCall, updatePath,
    finalPrep, finalCall, finalPath, MachineSeedPath.fragment inv.ret⟩

end Crypto.SHA512Blocks.X86_64.Caller
