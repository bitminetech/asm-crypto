import Proofs.SHA512Blocks.X86OrdinaryInitialized

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.X86_64 (byteView_read byteView_write64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority Replay)
open Crypto.SHA512Block.X86_64 (MachineSeedPath MachineSeedCallView SeedCallPlacement seedDecode seedCall seedCallAccess
  wrapperSetup machineSeedCall_replays)
open Crypto.SHA512CallerRebindImage.X86_64 (entry init)
open Crypto.Ed25519.PublicKey.X86_64 (fragment_keepsOtherText)

theorem directKeepsText {decoder : Array UInt8 → Option Instr} {image code : List (Array UInt8)}
    {base address : Val} {authority : Authority} {s : Cpu} {off : Nat} {disp : Val}
    (call : SeedCallPlacement image base authority s off disp)
    (codeGrants : CodeAuthority code address authority) (before : loaded code address s) :
    loaded code address (step (seedCall disp) s) := by
  intro j inside
  let p := address + BitVec.ofNat 64 j
  have separate (b : Fin 8) : p ≠ s.regs.get .rsp - 8#64 + BitVec.ofNat 64 b.val := by
    intro eq
    have member : ({write := true, address := s.regs.get .rsp - 8#64, bytes := 8} :
        Crypto.ARM64.Imported.DataAccess) ∈ seedCallAccess s := by simp only [seedCallAccess, List.mem_singleton]
    have granted := call.grant.2 _ member p ⟨b.val, b.isLt, eq⟩
    exact codeGrants.separate p (codeGrants.code j inside).2 granted.2
  have memory := (call_operands s disp call.live call.canonical).2.2.2.2.2
  change UInt8.ofBitVec ((step (seedCall disp) s).mem.read p) = _
  rw [memory, ← byteView_read, byteView_write64,
    Crypto.ARM64.Imported.read8_write64_outside_ne _ _ _ _ separate, byteView_read]
  exact before j inside

structure OrdinaryInitExecution (base : Val) (rights : Authority) (s : Cpu) : Prop where
  start : WrapperPath base rights s (initSite s)
  call : MachineSeedCallView seedDecode entry base rights (initSite s) (initEntry s) 49#64
  init : ∃ events, Replay init (base + 80#64) rights (initEntry s) Crypto.SHA512.x86Ops events (initialized s)
  state : WrapperInitializedView base s

set_option maxRecDepth 8192 in
theorem ordinaryInit_replays {base : Val} {s : Cpu} {m : ByteList} {extent : Nat} {authority : Authority}
    (call : CallerEntry base s m extent authority) : OrdinaryInitExecution base (logicalAuthority base s m extent) s := by
  let rights := logicalAuthority base s m extent
  have mem := callerInitMemory call
  have place := callerInitPlacement call
  have atSite := fragment_keepsOtherText place.setup mem.initCode mem.initBytes
  have atInit := directKeepsText (decoder := seedDecode) place.call mem.initCode atSite
  have code : loaded Crypto.SHA512.X86Code (base + 80#64) (initEntry s) := wrapperFragments.1 ▸ atInit
  have wx (p : Val) (exec : rights.executable p) (write : rights.writable p) : False := by
    rcases write with out | frame
    · exact call.memory.digestImage p ⟨out, exec⟩
    · exact call.memory.frameImage p ⟨frame, exec⟩
  have initPath := Crypto.SHA512.X86_64.path place.initPC place.initLive code place.initGrants wx
  have branch := machineSeedCall_replays seedDecode entry base rights (initSite s) 26 49#64 (by decide)
    wrapperDispatches.1 place.call
  exact ⟨MachineSeedPath.fragment place.setup, branch, wrapperFragments.1.symm ▸ initPath, callerInitialized call⟩

end Crypto.SHA512Blocks.X86_64.Caller
