import Proofs.BlsFpMul.X86StandardNumeric

namespace Crypto.BlsFpMul.X86_64.StandardCall

open X86
open Crypto.BlsFpMul.X86_64 (stackSlots)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.HMACSHA256.X86_64 (popInstruction restoreSlot pop_step)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.X86_64 (step_add_operand)

def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def releaseSlot : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩
def remainingPops : List (GPR × Nat) := (stackSlots.take 6).reverse

def leaveHead (s : Cpu) := execute [clearStatus, releaseSlot] s

def popped (s : Cpu) := remainingPops.foldl restoreSlot (leaveHead s)

private theorem clears (s : Cpu) (live : s.ms = none) :
    X86.step clearStatus s = { s with
      regs := s.regs.set .rax 0#64
      rip := s.rip + 2#64
      flags := Flags.logic .d 0#64 (s.oracle.bits s.oracle.cursor) s.flags
      oracle := { s.oracle with cursor := s.oracle.cursor + 1 } } := by
  rw [clearStatus, step_xor_reg_reg _ _ _ live]
  simp [Value.trunc, Value.writeView, Size.mask]

private theorem head_effect (s : Cpu) (live : s.ms = none) :
    (leaveHead s).regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    (leaveHead s).regs.get .rax = 0#64 ∧ (leaveHead s).mem = s.mem ∧ (leaveHead s).ms = none := by
  simp (config := {decide := true}) [leaveHead, execute, clears, step_add_operand, releaseSlot, live,
    Cpu.setFlags, Cpu.setReg, Cpu.setRip, Cpu.readOperand, Value.trunc_q, Value.writeView_q,
    Regs.get_set_same, Regs.get_set_ne, Crypto.Poly1305.addWord_add]

private theorem run_restores (slots : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    execute (slots.map popInstruction) s = slots.foldl restoreSlot s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot rest ih =>
    simp only [List.map_cons, List.foldl_cons, execute, pop_step _ _ live]
    exact ih (restoreSlot s slot) live

structure ReturnFrame (s out : Cpu) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp + 64#64
  pc : out.rip = s.mem.readSize .q (s.regs.get .rsp + 56#64)
  status : out.regs.get .rax = 0#64
  r13 : out.regs.get .r13 = s.mem.readSize .q (s.regs.get .rsp + 24#64)
  r12 : out.regs.get .r12 = s.mem.readSize .q (s.regs.get .rsp + 32#64)
  rbp : out.regs.get .rbp = s.mem.readSize .q (s.regs.get .rsp + 40#64)
  rbx : out.regs.get .rbx = s.mem.readSize .q (s.regs.get .rsp + 48#64)
  r14 : out.regs.get .r14 = s.mem.readSize .q (s.regs.get .rsp + 16#64)
  r15 : out.regs.get .r15 = s.mem.readSize .q (s.regs.get .rsp + 8#64)
  memory : out.mem = s.mem
  live : out.ms = none

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem leave_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.mem.readSize .q (s.regs.get .rsp + 56#64)) = true) :
    ReturnFrame s (execute leave s) := by
  have head := head_effect s live
  have shape : leave = [clearStatus, releaseSlot] ++ remainingPops.map popInstruction ++ [returnInstr] := by decide +kernel
  have parts : execute leave s = X86.step returnInstr (popped s) := by
    rw [shape, Crypto.BlsFpMul.X86_64.execute_append, Crypto.BlsFpMul.X86_64.execute_append]
    change execute [returnInstr] (execute (remainingPops.map popInstruction) (leaveHead s)) = _
    rw [run_restores _ _ head.2.2.2]
    rfl
  have facts : (popped s).regs.get .rsp = s.regs.get .rsp + 56#64 ∧
      (popped s).regs.get .rax = 0#64 ∧ (popped s).mem = s.mem ∧ (popped s).ms = none := by
    simp (config := {decide := true}) [popped, remainingPops, stackSlots, restoreSlot,
      Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc, head.1, head.2.1, head.2.2.1, head.2.2.2]
  rw [parts]
  have read : canonical ((popped s).mem.readSize .q ((popped s).regs.get .rsp)) = true := by
    rw [facts.2.2.1, facts.1]; exact target
  constructor <;>
    simp (config := {decide := true}) [returnInstr, X86.step, Cpu.stopped, facts.2.2.2, read,
      Cpu.readMem, Cpu.setReg, Value.writeView_q, Value.trunc_q, target, popped, remainingPops, stackSlots,
      restoreSlot, Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc,
      head.1, head.2.1, head.2.2.1, head.2.2.2]

end Crypto.BlsFpMul.X86_64.StandardCall
