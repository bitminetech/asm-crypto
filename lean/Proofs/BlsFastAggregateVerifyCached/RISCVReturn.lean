import Proofs.BlsFastAggregateVerifyCached.RISCVCapture
import Proofs.AES128CTR.RISCV64RegisterFrame

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

namespace Crypto.BlsFastAggregateVerifyCached.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.AES128CTR.RISCV64 (Op run_keeps_register)
open Crypto.BlsFp2Sgn0.RISCV64 (execute execute_append lift_execute)
open Crypto.Poly1305.RISCV64 (callerLeave caller_return_stack caller_return_memory)

def finish := (callerLeave 288).map Op.core

def returned (s : CPU) : CPU := execute finish s

private theorem returned_exec (s : CPU) :
    returned s = Crypto.Poly1305.RISCV64.execute (callerLeave 288) s := lift_execute _ _

theorem returned_address (s : CPU) :
    (returned s).pc = s.mem.read64 (s.reg 2#5 + 288#64) &&& ~~~(1#64) := by
  rw [returned_exec, Crypto.Poly1305.RISCV64.caller_return_pc]

theorem returned_saved (s : CPU) (slot : Crypto.HMACSHA256.RISCV64.FrameSlot)
    (present : slot ∈ Crypto.HMACSHA256.RISCV64.frameSlots) :
    (returned s).reg slot.register =
      s.mem.read64 (Crypto.Poly1305.RISCV64.frameSlotAddress 288 s slot) := by
  rw [returned_exec, Crypto.Poly1305.RISCV64.caller_return_slot _ _ _ present]

theorem returned_effect (s : CPU) :
    (returned s).reg 10#5 = s.reg 10#5 ∧
    (returned s).reg 2#5 = s.reg 2#5 + 400#64 ∧
    (returned s).mem = s.mem := by
  have saved : ∀ op ∈ finish, op.registerTarget ≠ some 10#5 := by decide +kernel
  refine ⟨run_keeps_register _ _ _ saved, ?_, ?_⟩
  · rw [returned_exec, caller_return_stack]
  · rw [returned_exec, caller_return_memory]

/-- Entry registers are restored from the same spill area at the shared return. -/
structure RestoredSlots (frame : Addr) (out : CPU) : Prop where
  address : out.pc = out.mem.read64 (frame + 288#64) &&& ~~~(1#64)
  register : ∀ slot ∈ Crypto.HMACSHA256.RISCV64.frameSlots, out.reg slot.register =
    out.mem.read64 (frame + Crypto.Poly1305.RISCV64.savedOffset 288 slot)

theorem restored_slots (s : CPU) {frame : Addr} (stack : s.reg 2#5 = frame) :
    RestoredSlots frame (returned s) := by
  have mem := (returned_effect s).2.2
  refine ⟨?_, ?_⟩
  · rw [returned_address, mem, stack]
  · intro slot hit
    rw [returned_saved s slot hit, mem, Crypto.Poly1305.RISCV64.frameSlotAddress, stack]

set_option maxRecDepth 40000 in
set_option maxHeartbeats 12000000 in
theorem finish_code : finish = (code.drop 148).take 15 := by decide +kernel

#print axioms returned_address
#print axioms returned_saved
#print axioms returned_effect
#print axioms restored_slots
#print axioms finish_code

end Crypto.BlsFastAggregateVerifyCached.RISCV64
