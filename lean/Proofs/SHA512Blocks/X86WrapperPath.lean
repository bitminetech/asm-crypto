import Proofs.SHA512Blocks.X86SeedWrapper
import Proofs.SHA512Blocks.X86UpdatePath
import Proofs.SHA512Blocks.X86FinalPath

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (LeafGrants)
open Crypto.SHA512Block.X86_64 (wrapperSetup updateArgs finalArgs wrapperRestore seedDecode seedCall
  SeedCallPlacement MachineSeedCallView MachineSeedPath machineSeedCall_replays)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512CallerRebindImage.X86_64 (entry init)

def arbitraryUpdated (s : Cpu) (length : Val) := tailReturned (afterBlocks (updateEntry s)) (length.toNat % 128)
def arbitraryFinalSite (s : Cpu) (length : Val) := run finalArgs (arbitraryUpdated s length)
def arbitraryFinalEntry (s : Cpu) (length : Val) := step (seedCall 443#64) (arbitraryFinalSite s length)
def arbitraryFinalized (s : Cpu) (length : Val) := finalDone (arbitraryFinalEntry s length) length
def arbitraryDone (s : Cpu) (length : Val) := run wrapperRestore (arbitraryFinalized s length)

structure WrapperPlacement (base : Val) (rights : Authority) (s : Cpu) (length : Val) where
  setup : WrapperAccess base rights s wrapperSetup
  callInit : SeedCallPlacement entry base rights (initSite s) 26 49#64
  initLive : (initEntry s).ms = none
  initText : loaded init (base + 80#64) (initEntry s)
  initGrants : LeafGrants Crypto.SHA512.X86_64.leaf (base + 80#64) rights
    (Crypto.SHA512.X86_64.leafEntry (initEntry s))
  wx : ∀ p, rights.executable p → ¬rights.writable p
  prepareUpdate : WrapperAccess base rights (initialized s) updateArgs
  callUpdate : SeedCallPlacement entry base rights (updateSite s) 37 134#64
  update : UpdatePlacement (base + 176#64) rights (updateEntry s) (length.toNat % 128)
  prepareFinal : WrapperAccess base rights (arbitraryUpdated s length) finalArgs
  callFinal : SeedCallPlacement entry base rights (arbitraryFinalSite s length) 48 443#64
  finalize : FinalPlacement (base + 496#64) rights (arbitraryFinalEntry s length) length
  ret : WrapperAccess base rights (arbitraryFinalized s length) wrapperRestore

structure RepairedWrapper (base : Val) (rights : Authority) (s : Cpu) (length : Val) : Prop where
  setup : WrapperPath base rights s (initSite s)
  callInit : MachineSeedCallView seedDecode entry base rights (initSite s) (initEntry s) 49#64
  init : ∃ events, Crypto.Poly1305.X86_64.Replay init (base + 80#64) rights
    (initEntry s) Crypto.SHA512.x86Ops events (initialized s)
  prepareUpdate : WrapperPath base rights (initialized s) (updateSite s)
  callUpdate : MachineSeedCallView seedDecode entry base rights (updateSite s) (updateEntry s) 134#64
  update : RepairedUpdate (base + 176#64) rights (updateEntry s) (length.toNat % 128)
  prepareFinal : WrapperPath base rights (arbitraryUpdated s length) (arbitraryFinalSite s length)
  callFinal : MachineSeedCallView seedDecode entry base rights (arbitraryFinalSite s length) (arbitraryFinalEntry s length) 443#64
  finalize : FinalPath (base + 496#64) rights (arbitraryFinalEntry s length) length
  ret : WrapperPath base rights (arbitraryFinalized s length) (arbitraryDone s length)

set_option maxRecDepth 8192 in
theorem wrapper_replays {base : Val} {rights : Authority} {s : Cpu} {length : Val}
    (inv : WrapperPlacement base rights s length) : RepairedWrapper base rights s length := by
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
  have updatePath := update_replays inv.update
  have finalPrep := MachineSeedPath.fragment inv.prepareFinal
  have finalCall := machineSeedCall_replays seedDecode entry base rights (arbitraryFinalSite s length) 48 443#64
    (by decide) wrapperDispatches.2.2 inv.callFinal
  have finalPath := final_replays inv.finalize
  exact ⟨setup, initCall, wrapperFragments.1.symm ▸ initPath, updatePrep, updateCall, updatePath,
    finalPrep, finalCall, finalPath, MachineSeedPath.fragment inv.ret⟩

end Crypto.SHA512Blocks.X86_64.Caller
