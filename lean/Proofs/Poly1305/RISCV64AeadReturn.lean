import Proofs.Poly1305.RISCV64AeadInit
import Proofs.Poly1305.RISCV64MacFinish

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg Access Width)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots frameSlot_mem frameSlot_index)

def aeadExitOffset : AeadMode → Nat
  | .seal => 0xee
  | .openPacket => 0x104

set_option maxRecDepth 8192 in
private theorem exit_fragment (mode : AeadMode) :
    checkFragment (routineInstructions (aeadRoutine mode)) (aeadExitOffset mode) (callerLeave 160) = true := by
  cases mode
  · exact caller_frames_checked.2.2.2.1
  · exact caller_frames_checked.2.2.2.2.2

structure AeadReturnReady {base mode} (call : AeadInvocation base mode) (s : CPU) : Prop where
  pc : s.pc = routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (aeadExitOffset mode)
  stack : s.reg 2#5 = aeadWorkspace call.cpu
  saved : ∀ i : Fin 13, s.mem.read64 (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val)) =
    call.cpu.reg (frameSlot i.val).register

set_option maxRecDepth 8192 in
set_option maxHeartbeats 11500000 in
theorem aead_return {base mode} (call : AeadInvocation base mode) {s first}
    (prior : AeadReplay mode base call.cpu first s) (ready : AeadReturnReady call s) :
    ∃ out events, AeadReplay mode base call.cpu (first ++ events) out ∧
      Replay (routineInstructions (aeadRoutine mode)) (routineAddress base (aeadRoutine mode))
        s (callerLeave 160) events out ∧
      events.length = 15 ∧ out.pc = call.cpu.reg 1#5 ∧ out.reg 2#5 = call.cpu.reg 2#5 ∧
      out.mem = s.mem ∧ out.reg 10#5 = s.reg 10#5 ∧
      (∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register) ∧
      TerminalTrace (callerLeave 160).dropLast (scalar .ret 2)
        (routineAddress base (aeadRoutine mode) + BitVec.ofNat 64 (aeadExitOffset mode))
        [(2#5, aeadWorkspace call.cpu)] events := by
  have slot (i : Nat) : s.reg 2#5 + BitVec.ofNat 64 (160 + 8 * i) = savedBase call.cpu + BitVec.ofNat 64 (8 * i) := by
    rw [ready.stack, aead_workspace, aead_saved, BitVec.add_assoc, ← BitVec.ofNat_add,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  have permits : DataGrants (callerLeave 160) s := by
    apply data_grants_of_events
    rw [caller_return_events]
    intro a present
    obtain ⟨item, member, rfl⟩ := List.mem_map.mp present
    have fits : item.index < 13 := (show ∀ item ∈ frameSlots, item.index < 13 by decide +kernel) item member
    simp only [Access.permitted, Width.bytes, beq_iff_eq, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [frameSlotAddress, savedOffset]
      exact aligned_add _ _ (ready.stack.symm ▸ aead_workspace_aligned call) (by rw [BitVec.toNat_ofNat]; omega)
    · rw [frameSlotAddress, savedOffset, slot, aead_saved, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (prior.memory_grants _ _).2 (call.stack_canRead _ 8 (by omega))
  obtain ⟨events, run, tail⟩ := prior.fragment call (exit_fragment mode) ready.pc permits
  let out := execute (callerLeave 160) s
  refine ⟨out, events, run, tail, tail.event_count, ?_, ?_, caller_return_memory _ _, ?_, ?_, ?_⟩
  · change (execute (callerLeave 160) s).pc = _
    rw [caller_return_pc]
    have one := ready.saved ⟨0, by decide⟩
    change s.mem.read64 (savedBase call.cpu + 0#64) = call.cpu.reg 1#5 at one
    rw [BitVec.add_zero] at one
    have address := slot 0
    change s.reg 2#5 + 160#64 = savedBase call.cpu + 0#64 at address
    rw [BitVec.add_zero] at address
    rw [address, one]
    exact align_link _ call.returnAlign
  · change (execute (callerLeave 160) s).reg 2#5 = _
    rw [caller_return_stack, ready.stack, aeadWorkspace, reservedStack, BitVec.sub_add_cancel]
  · exact execute_keeps_register _ _ _ (by decide +kernel)
  · intro i
    change (execute (callerLeave 160) s).reg (frameSlot i.val).register = _
    rw [caller_return_slot _ _ _ (frameSlot_mem i), frameSlotAddress, savedOffset, frameSlot_index, slot]
    exact ready.saved i
  · apply TerminalTrace.of_replay tail ready.pc
    intro pair member
    obtain rfl := List.mem_singleton.mp member
    exact ready.stack

end Crypto.Poly1305.RISCV64
