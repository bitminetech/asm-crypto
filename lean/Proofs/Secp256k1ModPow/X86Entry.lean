import Proofs.Secp256k1ModPow.X86Products

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect execute_append)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister frame_saved_memory pushedMemory run_save_registers)

def allocate : List Instr := [stackChange .sub, move .rbx .rcx, move .rbp .rsi, move .r12 .rdx]

theorem sub_stack (s : Cpu) (live : s.ms = none) :
    step (stackChange .sub) s = {s with
      regs := s.regs.set .rsp (s.regs.get .rsp - 104#64),
      flags := Flags.sub .q (s.regs.get .rsp) 104#64 s.flags, rip := s.rip + 4#64} := by
  simp [stackChange, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Value.writeView, Flags.subResult]

structure Allocation (s out : Cpu) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp - 104#64
  memory : out.mem = s.mem
  pc : out.rip = s.rip + 13#64
  live : out.ms = none
  input : out.regs.get .rdi = s.regs.get .rdi
  output : out.regs.get .rbx = s.regs.get .rcx
  exponent : out.regs.get .rbp = s.regs.get .rsi
  table : out.regs.get .r12 = s.regs.get .rdx

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 8192 in
theorem allocated (s : Cpu) (live : s.ms = none) : Allocation s (execute allocate s) := by
  constructor <;> simp (config := {decide := true}) [allocate, execute, sub_stack, move_effect, live,
    Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]

def opened (s : Cpu) : Cpu := execute (Crypto.P256.ModMul.X86_64.pushCode ++ allocate) s

structure Opened (s out : Cpu) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp - 152#64
  memory : out.mem = pushedMemory s 6
  pc : out.rip = s.rip + 23#64
  live : out.ms = none
  input : out.regs.get .rdi = s.regs.get .rdi
  output : out.regs.get .rbx = s.regs.get .rcx
  exponent : out.regs.get .rbp = s.regs.get .rsi
  table : out.regs.get .r12 = s.regs.get .rdx

private def pushed (s : Cpu) : Cpu := saveSlots.foldl saveRegister s

private theorem pushed_pc (s : Cpu) : (pushed s).rip = s.rip + 10#64 := by
  simp [pushed, saveSlots, saveRegister, BitVec.add_assoc]

private theorem pushed_sp (s : Cpu) : (pushed s).regs.get .rsp = s.regs.get .rsp - 48#64 := by
  simp [pushed, saveSlots, saveRegister, Regs.get_set_same, BitVec.sub_sub]

theorem push_control (s : Cpu) (live : s.ms = none) :
    (execute Crypto.P256.ModMul.X86_64.pushCode s).rip = s.rip + 10#64 ∧
      (execute Crypto.P256.ModMul.X86_64.pushCode s).ms = none := by
  rw [show execute Crypto.P256.ModMul.X86_64.pushCode s = pushed s from run_save_registers saveSlots s live]
  exact ⟨pushed_pc s, live⟩

private theorem pushed_reg (s : Cpu) (r : GPR) (other : .rsp ≠ r) : (pushed s).regs.get r = s.regs.get r := by
  simp only [pushed, saveSlots, List.foldl_cons, List.foldl_nil, saveRegister, Regs.get_set_ne _ _ _ _ other]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3700000 in
theorem opened_effect (s : Cpu) (live : s.ms = none) : Opened s (opened s) := by
  have stacked : execute Crypto.P256.ModMul.X86_64.pushCode s = pushed s := run_save_registers saveSlots s live
  unfold opened
  rw [execute_append, stacked]
  change Opened s (execute allocate (pushed s))
  have active : (pushed s).ms = none := live
  have h := allocated (pushed s) active
  refine ⟨?_, h.memory.trans (frame_saved_memory .entry s), ?_, h.live,
    h.input.trans (pushed_reg s .rdi (by decide)), h.output.trans (pushed_reg s .rcx (by decide)),
    h.exponent.trans (pushed_reg s .rsi (by decide)), h.table.trans (pushed_reg s .rdx (by decide))⟩
  · rw [h.stack, pushed_sp, BitVec.sub_sub]
    rfl
  · rw [h.pc, pushed_pc, BitVec.add_assoc]
    rfl

theorem entry_split : enter = (Crypto.P256.ModMul.X86_64.pushCode ++ allocate) ++ (copyBase ++ copyOne ++ [counterInit]) := rfl

end Crypto.Secp256k1.ModPow.X86_64
