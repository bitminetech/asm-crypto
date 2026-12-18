import Proofs.BlsG2Decode.X86Image
import Proofs.BlsG1Uncompress.X86StatusBranch

set_option maxRecDepth 30000

namespace Crypto.BlsG2Decode.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def statusTest : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def statusBranch : Instr := ⟨.jcc .ne 567#64, 6⟩

theorem status_instructions (accelerated : Bool) :
    wrapperInstruction accelerated 32 = some statusTest ∧
      wrapperInstruction accelerated 35 = some statusBranch := by
  cases accelerated <;> decide +kernel

structure Routed (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if s.regs.get .rax = 0 then 9#64 else 9#64 + 567#64)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

theorem route_status (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 9#64 + 567#64) = true) :
    Routed s (execute [statusTest, statusBranch] s) := by
  let mid := step statusTest s
  have facts : mid.rip = s.rip + 3#64 ∧ mid.regs = s.regs ∧ mid.mem = s.mem ∧ mid.ms = none ∧
      Cc.ne.eval mid.flags = !(s.regs.get .rax == 0#64) := by
    simp [mid, statusTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic,
      Flags.fromResult, Value.isZero, Value.trunc_q, Oracle.draw]
  obtain ⟨pos, regs, mem, alive, flag⟩ := facts
  have branchTarget : canonical (mid.rip + 573#64) = true := by
    have same : mid.rip + 573#64 = s.rip + 9#64 + 567#64 := by
      rw [pos]; bv_omega
    rw [same]; exact target
  change Routed s (step statusBranch mid)
  by_cases zero : s.regs.get .rax = 0#64
  · have transition : step statusBranch mid = {mid with rip := mid.rip + 6#64} := by
      simp [statusBranch, step, Cpu.stopped, alive, flag, zero, Cpu.setRip, Op.lockIllegal]
    rw [transition]
    refine ⟨?_, regs, mem, alive⟩
    simp [zero, pos, BitVec.add_assoc]
  · have transition : step statusBranch mid = {mid with rip := mid.rip + (6#64 + 567#64)} := by
      simp [statusBranch, step, Cpu.stopped, alive, flag, zero, Cpu.setRipChecked,
        Op.lockIllegal, branchTarget, BitVec.add_assoc]
    rw [transition]
    refine ⟨?_, regs, mem, alive⟩
    rw [pos]
    simp [zero, BitVec.add_assoc]

#print axioms status_instructions
#print axioms route_status

end Crypto.BlsG2Decode.X86_64
