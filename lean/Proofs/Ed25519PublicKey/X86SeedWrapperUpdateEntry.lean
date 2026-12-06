import Proofs.Ed25519PublicKey.X86SeedWrapperInitResult

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (direct_call store64_outside)
open Crypto.ARM64.Imported (address_delta)

theorem updateReady_effect (s : Cpu) (live : s.ms = none) :
    let out := run updateArgs s
    out.rip = s.rip + 6#64 ∧ out.ms = none ∧
      out.regs.get .rsp = s.regs.get .rsp ∧ out.regs.get .rdi = s.regs.get .rsp ∧
      out.regs.get .rsi = s.regs.get .rbx ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [updateArgs, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

structure WrapperUpdateEntryView (base : Val) (s : Cpu) : Prop where
  pc : (wrapperUpdateEntry s).rip = base + 176#64
  live : (wrapperUpdateEntry s).ms = none
  stack : (wrapperUpdateEntry s).regs.get .rsp = s.regs.get .rsp - 272#64
  ctx : (wrapperUpdateEntry s).regs.get .rdi = s.regs.get .rsp - 264#64
  descriptor : (wrapperUpdateEntry s).regs.get .rsi = s.regs.get .rdi
  memory : ∃ link : Val, (wrapperUpdateEntry s).mem =
    (wrapperInitialized s).mem.writeSize .q (s.regs.get .rsp - 272#64) link
  count : (wrapperUpdateEntry s).mem.readSize .q ((wrapperUpdateEntry s).regs.get .rdi + 64#64) = 0#64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4500000 in
theorem seedWrapperUpdate_entryView {base auth s} (c : SeedWrapperInitMemory base auth s)
    (input : SeedInitReferenceRead base s) (target : canonical (base + 176#64) = true) :
    WrapperUpdateEntryView base s := by
  let init := wrapperInitialized s
  let before := wrapperInitSite s
  let ready := wrapperUpdateSite s
  let entry := wrapperUpdateEntry s
  have caller := wrapperInitSite_view c
  have placement := seedWrapperInit_placement c
  have view := seedWrapper_initializedView c input
  have args := updateReady_effect init view.live
  have readyPC : ready.rip = base + 37#64 := by
    change (run updateArgs init).rip = _
    rw [args.1, view.pc, BitVec.add_assoc]
    rfl
  have readySP : ready.regs.get .rsp = s.regs.get .rsp - 264#64 := args.2.2.1.trans view.stack
  have readyCtx : ready.regs.get .rdi = s.regs.get .rsp - 264#64 := args.2.2.2.1.trans view.stack
  have callPC : ready.rip + 5#64 + 134#64 = base + 176#64 := by
    rw [readyPC]
    simp only [BitVec.add_assoc]
    rfl
  have readyLive : ready.ms = none := args.2.1
  have legal : canonical (ready.rip + 5#64 + 134#64) = true := by rw [callPC]; exact target
  have initArgs := call_operands before 49#64 caller.live placement.call.canonical
  have saved : init.regs.get .rbx = s.regs.get .rdi :=
    (view.saved .rbx (by decide) (by decide)).trans (initArgs.2.2.2.1.trans caller.descriptor)
  have detail := call_operands ready 134#64 readyLive legal
  have next : entry = _ := direct_call ready 134#64 readyLive legal
  have sp : entry.regs.get .rsp = s.regs.get .rsp - 272#64 := by
    have effect : entry.regs.get .rsp = ready.regs.get .rsp - 8#64 := detail.2.2.2.2.1
    rw [effect, readySP, BitVec.sub_sub]
    rfl
  have ctx : entry.regs.get .rdi = s.regs.get .rsp - 264#64 := detail.1.trans readyCtx
  have source : entry.regs.get .rsi = s.regs.get .rdi := detail.2.1.trans (args.2.2.2.2.1.trans saved)
  have mem : entry.mem =
      init.mem.writeSize .q (s.regs.get .rsp - 272#64) (ready.rip + 5#64) := by
    have effect : entry.mem = ready.mem.writeSize .q (ready.regs.get .rsp - 8#64) (ready.rip + 5#64) :=
      detail.2.2.2.2.2
    rw [effect, readySP, BitVec.sub_sub]
    rw [show ready.mem = init.mem from args.2.2.2.2.2]
    rfl
  refine ⟨?_, ?_, sp, ctx, source, ⟨_, mem⟩, ?_⟩
  · change entry.rip = _
    rw [next]
    exact callPC
  · change entry.ms = none
    rw [next]
    exact readyLive
  · change entry.mem.readSize .q (entry.regs.get .rdi + 64#64) = _
    rw [ctx]
    have addr : s.regs.get .rsp - 264#64 + 64#64 = (s.regs.get .rsp - 272#64) + 72#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have count : entry.mem.readSize .q (s.regs.get .rsp - 264#64 + 64#64) =
        init.mem.readSize .q (s.regs.get .rsp - 264#64 + 64#64) := by
      apply Mem.readN_congr
      intro j hj
      change j < 8 at hj
      rw [mem]
      apply store64_outside
      rw [addr, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 72 = 72#64 from rfl, ← BitVec.ofNat_add,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 72 + j < 2^64 by omega)]
      omega
    exact count.trans view.count

set_option maxRecDepth 8192 in
theorem seedWrapperUpdate_output {base auth s}
    (c : SeedWrapperInitMemory base auth s) (input : SeedInitReferenceRead base s)
    (target : canonical (base + 176#64) = true) :
    (wrapperUpdateEntry s).regs.get .rbp = s.regs.get .rsi := by
  let ready := wrapperUpdateSite s
  let init := wrapperInitialized s
  have initSite := wrapperInitSite_view c
  have placement := seedWrapperInit_placement c
  have initialized := seedWrapper_initializedView c input
  have args := updateReady_effect init initialized.live
  have readyPC : ready.rip + 5#64 + 134#64 = base + 176#64 := by
    rw [show ready.rip = _ from args.1, initialized.pc]
    simp only [BitVec.add_assoc]
    rfl
  have initEntered : (wrapperInitEntry s).regs.get .rbp = s.regs.get .rsi := by
    rw [show wrapperInitEntry s = _ from direct_call (wrapperInitSite s) 49#64 initSite.live placement.call.canonical]
    change (Cpu.push (wrapperInitSite s) .q ((wrapperInitSite s).rip + 5#64)).regs.get .rbp = _
    simpa [Cpu.push, Cpu.setReg, Regs.get_set_ne] using initSite.output
  have readyOutput : ready.regs.get .rbp = init.regs.get .rbp := by
    change (run updateArgs init).regs.get .rbp = _
    have live : init.ms = none := initialized.live
    simp (config := {decide := true}) [updateArgs, step, Cpu.stopped, live, Cpu.readOperand,
      Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView, Value.trunc_q, Regs.get_set_ne]
  rw [show wrapperUpdateEntry s = _ from direct_call ready 134#64 args.2.1 (readyPC.symm ▸ target)]
  change (Cpu.push ready .q (ready.rip + 5#64)).regs.get .rbp = _
  have held : (Cpu.push ready .q (ready.rip + 5#64)).regs.get .rbp = ready.regs.get .rbp := by
    simp [Cpu.push, Cpu.setReg, Regs.get_set_ne]
  exact held.trans (readyOutput.trans ((initialized.saved .rbp (by decide) (by decide)).trans initEntered))

end Crypto.Ed25519.PublicKey.X86_64
