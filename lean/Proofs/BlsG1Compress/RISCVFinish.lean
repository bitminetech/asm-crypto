import Proofs.BlsG1Compress.RISCVEmit
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (callerLeave frameSlotAddress savedOffset savedBase caller_return_slot
  caller_return_stack caller_return_pc caller_return_memory align_link)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot frameSlot frameSlot_index)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations caller_leave_data run_keeps_register)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fragment_replay)
open Crypto.BlsFp2Sgn0.RISCV64 (execute execute_append lift_execute)

private def statusOp : Op := insn (.addi 10 0 0) 2

def statusWritten (s : CPU) : CPU := statusOp.step s

def returned (s : CPU) : CPU := execute finish s

theorem status_effect (s : CPU) : statusWritten s = (s.advance 2).put 10#5 0#64 := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp [statusWritten, statusOp, insn, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero]

private theorem tail_exec (s : CPU) :
    returned s = Crypto.Poly1305.RISCV64.execute (callerLeave 112) (statusWritten s) := by
  unfold returned
  rw [show finish = [statusOp] ++ (callerLeave 112).map Op.core from rfl, execute_append, lift_execute]
  rfl

theorem saved_slot_address (origin s : CPU) (stack : s.reg 2#5 = origin.reg 2#5 - 224#64) (slot : FrameSlot) :
    frameSlotAddress 112 s slot = savedBase origin + BitVec.ofNat 64 (8 * slot.index) := by
  rw [frameSlotAddress, savedOffset, savedBase, stack, BitVec.ofNat_add]
  have offset : origin.reg 2#5 - 224#64 + BitVec.ofNat 64 112 = origin.reg 2#5 - 112#64 := by bv_omega
  rw [← BitVec.add_assoc, offset]

structure ReturnFacts (origin s : CPU) : Prop where
  pc : (returned s).pc = origin.reg 1#5
  stack : (returned s).reg 2#5 = origin.reg 2#5
  status : (returned s).reg 10#5 = 0#64
  saved : ∀ i : Fin 13, (returned s).reg (frameSlot i.val).register = origin.reg (frameSlot i.val).register
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), (returned s).reg r = s.reg r
  memory : (returned s).mem = s.mem

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5700000 in
theorem finish_effect {base : Addr} (c : Invocation base) {s : CPU}
    (stack : s.reg 2#5 = c.cpu.reg 2#5 - 224#64)
    (slots : ∀ i : Fin 13, s.mem.read64 (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (frameSlot i.val).register) : ReturnFacts c.cpu s := by
  have mem : (statusWritten s).mem = s.mem := by rw [status_effect]; rfl
  have sp : (statusWritten s).reg 2#5 = c.cpu.reg 2#5 - 224#64 := by
    rw [status_effect]
    simpa (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance] using stack
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tail_exec, caller_return_pc, mem, sp]
    have link := slots 0
    change s.mem.read64 (savedBase c.cpu + 0#64) = c.cpu.reg 1#5 at link
    rw [BitVec.add_zero] at link
    have atLink : c.cpu.reg 2#5 - 224#64 + BitVec.ofNat 64 112 = savedBase c.cpu := by
      unfold savedBase
      bv_omega
    rw [atLink, link]
    exact align_link _ c.alignedReturn
  · rw [tail_exec, caller_return_stack, sp]
    exact BitVec.sub_add_cancel _ _
  · rw [tail_exec]
    have unchanged : ∀ op ∈ (callerLeave 112).map Op.core, op.registerTarget ≠ some 10#5 := by decide +kernel
    rw [← lift_execute]
    change (Crypto.AES128CTR.RISCV64.runDecoded ((callerLeave 112).map Op.core) (statusWritten s)).reg 10#5 = _
    rw [run_keeps_register _ _ _ unchanged, status_effect]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  · intro i
    have present : frameSlot i.val ∈ frameSlots := Crypto.HMACSHA256.RISCV64.frameSlot_mem i
    rw [tail_exec, caller_return_slot _ _ _ present, saved_slot_address c.cpu (statusWritten s) sp, mem,
      frameSlot_index i]
    exact slots i
  · intro r seen
    have unchanged : ∀ r ∈ ([3#5, 4#5] : List Reg), ∀ op ∈ finish, op.registerTarget ≠ some r := by decide +kernel
    exact run_keeps_register finish s r (unchanged r seen)
  · rw [tail_exec, caller_return_memory, mem]

private theorem finish_grants {base : Addr} (c : Invocation base) {s : CPU}
    (stack : s.reg 2#5 = c.cpu.reg 2#5 - 224#64) (ctx : Context c s) : DataGrants finish s := by
  change DataGrants (statusOp :: (callerLeave 112).map Op.core) s
  refine ⟨rfl, caller_leave_data (statusWritten s) 112 ?_⟩
  intro slot inside
  have index : slot.index < 13 := by
    have all : frameSlots.all (fun a => decide (a.index < 13)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp all slot inside)
  rw [status_effect]
  have sp : ((s.advance 2).put 10#5 0#64).reg 2#5 = c.cpu.reg 2#5 - 224#64 := by
    simpa (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance] using stack
  rw [sp, savedOffset]
  change (Access.read (c.cpu.reg 2#5 - 224#64 + BitVec.ofNat 64 (112 + 8 * slot.index)) .double).permitted s.mem = true
  have address : c.cpu.reg 2#5 - 224#64 + BitVec.ofNat 64 (112 + 8 * slot.index) =
      (frame c.cpu).base + BitVec.ofNat 64 (1488 + 8 * slot.index) := by
    change c.cpu.reg 2#5 - 224#64 + BitVec.ofNat 64 (112 + 8 * slot.index) =
      c.cpu.reg 2#5 - 1600#64 + BitVec.ofNat 64 (1488 + 8 * slot.index)
    rw [BitVec.ofNat_add, BitVec.ofNat_add]
    bv_omega
  rw [address]
  exact ctx.allowed _ (Crypto.BlsFp2Inverse.RISCV64.range_read (frame_valid c) (frame_aligned c) c.readFrame _
    (by omega) (by change 1488 + 8 * slot.index + 8 ≤ 1600; omega))

theorem finish_native {base : Addr} (c : Invocation base) {s : CPU} (pc : s.pc = base + 110#64)
    (stack : s.reg 2#5 = c.cpu.reg 2#5 - 224#64) (ctx : Context c s) :
    Replay riscvInstructions base s (observations finish s) (returned s) :=
  fragment_replay wrapper_segments.2.2.2.2 pc (ctx.loaded .wrapper) (ctx.code_grant .wrapper) (finish_grants c stack ctx)

end Crypto.BlsG1Compress.RISCV64
