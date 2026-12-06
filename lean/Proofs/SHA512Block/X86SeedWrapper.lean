import Proofs.SHA512Block.X86SeedFinal
import Proofs.SHA512Block.X86SeedUpdate
import Proofs.SHA512.X86Replay

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (callerEnter LeafGrants)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.X86_64.FieldReplay (decodeAt loaded)

def wrapperImage := Crypto.SHA512SeedImage.X86_64.entry
def wrapperInitImage := Crypto.SHA512SeedImage.X86_64.init

def wrapperSetup : List Instr := callerEnter 216#64 7 ++
  [⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
    ⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩]

def updateArgs : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩]

def finalArgs : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rsp), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩]

def wrapperRestore : List Instr := [⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩] ++ returnCode 216#64 7

set_option maxRecDepth 8192 in
theorem wrapperPaths_decode :
    wrapperInitImage = Crypto.SHA512.X86Code ∧
    (wrapperImage.take 10).mapM seedDecode = some wrapperSetup ∧
    ((wrapperImage.drop 11).take 2).mapM seedDecode = some updateArgs ∧
    ((wrapperImage.drop 14).take 2).mapM seedDecode = some finalArgs ∧
    (wrapperImage.drop 17).mapM seedDecode = some wrapperRestore := by decide +kernel

def wrapperInitSite (s : Cpu) := run wrapperSetup s
def wrapperInitEntry (s : Cpu) := step (seedCall 49#64) (wrapperInitSite s)
def wrapperInitialized (s : Cpu) := Crypto.SHA512.X86_64.x86Run (wrapperInitEntry s)
def wrapperUpdateSite (s : Cpu) := run updateArgs (wrapperInitialized s)
def wrapperUpdateEntry (s : Cpu) := step (seedCall 134#64) (wrapperUpdateSite s)
def wrapperUpdated (s : Cpu) := updateReturned (wrapperUpdateEntry s)
def wrapperFinalSite (s : Cpu) := run finalArgs (wrapperUpdated s)
def wrapperFinalEntry (s : Cpu) := step (seedCall 347#64) (wrapperFinalSite s)
def wrapperFinalized (s : Cpu) := finalReturned (wrapperFinalEntry s)
def wrapperReturned (s : Cpu) := run wrapperRestore (wrapperFinalized s)

abbrev WrapperPath := SeedPath wrapperImage
abbrev WrapperAccess := SeedAccess wrapperImage

structure SeedWrapperPlacement (base : Val) (authority : Authority) (s : Cpu) where
  setup : WrapperAccess base authority s wrapperSetup
  callInit : SeedCallPlacement wrapperImage base authority (wrapperInitSite s) 26 49#64
  initLive : (wrapperInitEntry s).ms = none
  initText : loaded wrapperInitImage (base + 80#64) (wrapperInitEntry s)
  initGrants : LeafGrants Crypto.SHA512.X86_64.leaf (base + 80#64) authority
    (Crypto.SHA512.X86_64.leafEntry (wrapperInitEntry s))
  wx : ∀ p, authority.executable p → ¬authority.writable p
  prepareUpdate : WrapperAccess base authority (wrapperInitialized s) updateArgs
  callUpdate : SeedCallPlacement wrapperImage base authority (wrapperUpdateSite s) 37 134#64
  update : SeedUpdatePlacement (base + 176#64) authority (wrapperUpdateEntry s)
  prepareFinal : WrapperAccess base authority (wrapperUpdated s) finalArgs
  callFinal : SeedCallPlacement wrapperImage base authority (wrapperFinalSite s) 48 347#64
  finalize : SeedFinalPlacement (base + 400#64) authority (wrapperFinalEntry s)
  ret : WrapperAccess base authority (wrapperFinalized s) wrapperRestore

structure SeedWrapperExecution (base : Val) (authority : Authority) (s : Cpu) : Prop where
  setup : WrapperPath base authority s (wrapperInitSite s)
  callInit : SeedCallView wrapperImage base authority (wrapperInitSite s) (wrapperInitEntry s) 49#64
  init : ∃ events, Crypto.Poly1305.X86_64.Replay wrapperInitImage (base + 80#64) authority
    (wrapperInitEntry s) Crypto.SHA512.x86Ops events (wrapperInitialized s)
  prepareUpdate : WrapperPath base authority (wrapperInitialized s) (wrapperUpdateSite s)
  callUpdate : SeedCallView wrapperImage base authority (wrapperUpdateSite s) (wrapperUpdateEntry s) 134#64
  update : UpdatePath (base + 176#64) authority (wrapperUpdateEntry s) (wrapperUpdated s)
  prepareFinal : WrapperPath base authority (wrapperUpdated s) (wrapperFinalSite s)
  callFinal : SeedCallView wrapperImage base authority (wrapperFinalSite s) (wrapperFinalEntry s) 347#64
  finalize : SeedFinalExecution (base + 400#64) authority (wrapperFinalEntry s)
  ret : WrapperPath base authority (wrapperFinalized s) (wrapperReturned s)

attribute [local irreducible] run updateReturned finalReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedWrapper_replays (base : Val) (authority : Authority) (s : Cpu) (ready : SeedWrapperPlacement base authority s) :
    SeedWrapperExecution base authority s := by
  have setup := SeedPath.fragment ready.setup
  have init := seedCall_replays wrapperImage base authority (wrapperInitSite s) 26 49#64 (by decide) wrapper_calls.1 ready.callInit
  have initPC : (wrapperInitEntry s).rip = base + 80#64 := by
    rw [show (wrapperInitEntry s).rip = _ from init.pc, ready.callInit.site, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have initLoaded : loaded Crypto.SHA512.X86Code (base + 80#64) (wrapperInitEntry s) := by
    rw [← wrapperPaths_decode.1]
    exact ready.initText
  have nativeInit := Crypto.SHA512.X86_64.path initPC ready.initLive initLoaded ready.initGrants ready.wx
  have updateArgs := SeedPath.fragment ready.prepareUpdate
  have update := seedCall_replays wrapperImage base authority (wrapperUpdateSite s) 37 134#64
    (by decide) wrapper_calls.2.1 ready.callUpdate
  have nativeUpdate := seedUpdate_replays (base + 176#64) authority (wrapperUpdateEntry s) ready.update
  have finalArgs := SeedPath.fragment ready.prepareFinal
  have final := seedCall_replays wrapperImage base authority (wrapperFinalSite s) 48 347#64
    (by decide) wrapper_calls.2.2.1 ready.callFinal
  have nativeFinal := seedFinal_replays (base + 400#64) authority (wrapperFinalEntry s) ready.finalize
  have ret := SeedPath.fragment ready.ret
  refine ⟨setup, init, ?_, updateArgs, update, nativeUpdate, finalArgs, final, nativeFinal, ret⟩
  rw [wrapperPaths_decode.1]
  exact nativeInit

end Crypto.SHA512Block.X86_64
