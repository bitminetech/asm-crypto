import Proofs.SHA512OneShot.RISCV64CallerInitSail
import Proofs.SHA512OneShot.RISCV64UpdateFromCaller
import Proofs.Ed25519PublicKey.RISCV64CallerSHAUpdateSave

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Poly1305.RISCV64 (callerEnter caller_enter_execution savedBase execute_grants)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText seedWrapperInit_keepsText seedWrapperUpdateArgs_fromText
  SHAUpdateSaveMemory seedUpdateSave_fromMemory)

def wrapperUpdateSailArgs {base : Addr} (call : Invocation base) :=
  seedWrapperUpdateArgs_fromText call.view (wrapperInitSail_fromCaller call)
    (wrapperInitMemory_fromCaller call).wrapper (by
      have h := (wrapperInitMemory_fromCaller call).alignedPC
      omega)

theorem updateEntryPC {base : Addr} (call : Invocation base) :
    (seedWrapperUpdateEntry call.view).pc = base + 176#64 := by
  let s := call.view
  have init := wrapperInitSail_fromCaller call
  have evaluated := seedInitCall_result (seedWrapperInitEntry s) init.data
  have pc : s.pc = base := call.caller.pc
  rw [show (seedWrapperUpdateEntry s).pc = _ from (seedWrapperUpdate_effect (seedWrapperInitReturn s)).1.pc,
    show (seedWrapperInitReturn s).pc = _ from evaluated.returns,
    seedWrapperInitEntry, (seedWrapperInit_effect (seedWrapperEntered s)).1.ra,
    show (seedWrapperEntered s).pc = _ from (caller_enter_execution s 208).2.1,
    pc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem updateSaveRegion {base : Addr} (call : Invocation base) :
    (⟨savedBase (seedWrapperUpdateEntry call.view), 104⟩ : Region) = regionSlice call.memory.frame 752 104 := by
  let s := call.view
  let update := seedWrapperUpdateEntry s
  have proof := wrapperUpdateEntry_view s (callerInit call)
  have saved := updateEntered_stack update
  have sp : savedBase update = seedWrapperContext s - 112#64 := saved.symm.trans proof.sp
  have offset : seedWrapperContext s - 112#64 = call.memory.frame.base + 752#64 := by
    change s.reg 2#5 - 320#64 - 112#64 = s.reg 2#5 - 1184#64 + 752#64
    rw [BitVec.sub_sub, show 320#64 + 112#64 = 432#64 from rfl,
      show 1184#64 = 432#64 + 752#64 from rfl, ← BitVec.sub_sub, BitVec.sub_add_cancel]
  exact congrArg (fun p : Addr => (⟨p, 104⟩ : Region)) (sp.trans offset)

set_option maxRecDepth 8192 in
private theorem initialize_keepsWrite (s : CPU) (p : Addr) (n : Nat) :
    (seedWrapperUpdateEntry s).mem.canWrite p n = s.mem.canWrite p n := by
  have update := congrArg (fun m : Arm64.Memory => m.canWrite p n)
    (seedWrapperUpdate_effect (seedWrapperInitReturn s)).1.mem
  have init : (seedWrapperInitReturn s).mem.canWrite p n =
      (seedWrapperInitEntry s).mem.canWrite p n :=
    (execute_grants Crypto.SHA512.rvOps (seedWrapperInitEntry s) p n).1
  have args := congrArg (fun m : Arm64.Memory => m.canWrite p n)
    (seedWrapperInit_effect (seedWrapperEntered s)).1.mem
  exact update.trans (init.trans (args.trans (execute_grants (callerEnter 208) s p n).1))

set_option maxRecDepth 8192 in
theorem updateSaveMemory_fromCaller {base : Addr} (call : Invocation base) :
    SHAUpdateSaveMemory (seedWrapperUpdateEntry call.view) := by
  let s := call.view
  let update := seedWrapperUpdateEntry s
  let r : Region := ⟨savedBase update, 104⟩
  have pc := updateEntryPC call
  have text := call.codeSlice Crypto.SHA512SeedImage.RISCV64.update 176 208 (by decide) (by decide)
    (by decide +kernel) call.caller.code.updateCode
  have init := seedWrapperInit_keepsText (wrapperInitSail_fromCaller call) text
  have placed := init.segment (wrapperUpdateSailArgs call) (by decide +kernel) rfl
  have region := updateSaveRegion call
  have fit : 752 + 104 ≤ call.memory.frame.bytes := by change 752 + 104 ≤ 1184; decide
  have atSlice : r = regionSlice call.memory.frame 752 104 := region
  have valid : r.Valid := atSlice.symm ▸ regionSlice_valid _ 752 104 call.caller.memory.frameValid fit
  have inside : ∀ p, r.Contains p → call.memory.frame.Contains p := by
    intro p h
    exact regionSlice_inside _ 752 104 call.caller.memory.frameValid fit p (atSlice ▸ h)
  refine ⟨pc.symm ▸ placed, ?_, ?_, ?_, ?_⟩
  · change update.pc.toNat % 2 = 0
    rw [pc, BitVec.toNat_add]
    have h := call.caller.imageAligned
    change (base.toNat + 176) % 2^64 % 2 = 0
    omega
  · have entry := wrapperUpdateEntry_view s (callerInit call)
    rw [show savedBase update = _ from (updateEntered_stack update).symm.trans entry.sp]
    change (s.reg 2#5 - 320#64 - 112#64).toNat % 8 = 0
    rw [BitVec.sub_sub, BitVec.toNat_sub]
    have h : (s.reg 2#5).toNat % 16 = 0 := call.caller.stackAligned
    change (2^64 - 432 + (s.reg 2#5).toNat) % 2^64 % 8 = 0
    omega
  · exact call.spanRAM r valid (by change 0 < 104; decide) (fun p h => .inr (.inr (inside p h)))
  · rw [initialize_keepsWrite]
    exact call.spanWrite r valid (fun p h => .inr (inside p h))

def updateSaveSail_fromCaller {base : Addr} (call : Invocation base) :=
  seedUpdateSave_fromMemory _ (updateSaveMemory_fromCaller call)

end Crypto.SHA512OneShot.RISCV64
