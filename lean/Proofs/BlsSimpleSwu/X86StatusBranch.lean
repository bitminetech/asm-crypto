import Proofs.BlsSimpleSwu.X86CheckedFragments

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3000000
namespace Crypto.BlsSimpleSwu.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def statusTest : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def statusBranch (second : Bool) : Instr := if second then ⟨.jcc .ne 447, 6⟩ else ⟨.jcc .e 77, 2⟩
def rootCheck (second : Bool) := if second then secondTest else firstTest
def rootTarget (second : Bool) : Val := if second then 456 else 82
def rootAdvance (second : Bool) (status : Val) : Val :=
  if status = 0 then (if second then 9 else 82) else (if second then 456 else 5)

theorem root_shape (second : Bool) : rootCheck second = [statusTest,statusBranch second] := by
  cases second <;> decide +kernel

theorem jump_decode : jump = [⟨.jmp (.rel 142),5⟩] := by decide +kernel

structure Routed (second : Bool) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + rootAdvance second (s.regs.get .rax)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

theorem route_status (second : Bool) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + rootTarget second) = true) :
    Routed second s (execute (rootCheck second) s) := by
  rw [root_shape]
  let mid := step statusTest s
  have facts : mid.rip = s.rip + 3#64 ∧ mid.regs = s.regs ∧ mid.mem = s.mem ∧ mid.ms = none ∧
      Cc.ne.eval mid.flags = !(s.regs.get .rax == 0#64) ∧ Cc.e.eval mid.flags = (s.regs.get .rax == 0#64) := by
    simp [mid, statusTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic,
      Flags.fromResult, Value.isZero, Value.trunc_q, Oracle.draw]
  obtain ⟨pos, regs, mem, alive, ne, eq⟩ := facts
  change Routed second s (step (statusBranch second) mid)
  cases second
  · have taken : canonical (mid.rip + 79#64) = true := by
      rw [pos,BitVec.add_assoc]; exact target
    by_cases zero : s.regs.get .rax = 0#64
    · have transition : step (statusBranch false) mid = {mid with rip := mid.rip + (2#64 + 77#64)} := by
        simp [statusBranch,step,Cpu.stopped,alive,eq,zero,Cpu.setRipChecked,Op.lockIllegal,taken,BitVec.add_assoc]
      rw [transition]
      refine ⟨?_,regs,mem,alive⟩
      simp [rootAdvance,zero,pos,BitVec.add_assoc]
    · have transition : step (statusBranch false) mid = {mid with rip := mid.rip + 2#64} := by
        simp [statusBranch,step,Cpu.stopped,alive,eq,zero,Cpu.setRip,Op.lockIllegal]
      rw [transition]
      refine ⟨?_,regs,mem,alive⟩
      simp [rootAdvance,zero,pos,BitVec.add_assoc]
  · have taken : canonical (mid.rip + 453#64) = true := by
      rw [pos,BitVec.add_assoc]; exact target
    by_cases zero : s.regs.get .rax = 0#64
    · have transition : step (statusBranch true) mid = {mid with rip := mid.rip + 6#64} := by
        simp [statusBranch,step,Cpu.stopped,alive,ne,zero,Cpu.setRip,Op.lockIllegal]
      rw [transition]
      refine ⟨?_,regs,mem,alive⟩
      simp [rootAdvance,zero,pos,BitVec.add_assoc]
    · have transition : step (statusBranch true) mid = {mid with rip := mid.rip + (6#64 + 447#64)} := by
        simp [statusBranch,step,Cpu.stopped,alive,ne,zero,Cpu.setRipChecked,Op.lockIllegal,taken,BitVec.add_assoc]
      rw [transition]
      refine ⟨?_,regs,mem,alive⟩
      simp [rootAdvance,zero,pos,BitVec.add_assoc]

#print axioms root_shape
#print axioms jump_decode
#print axioms route_status

end Crypto.BlsSimpleSwu.X86_64
