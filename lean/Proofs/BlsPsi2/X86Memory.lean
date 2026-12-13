import Proofs.BlsFpNeg.X86Code
import X86.Effects

namespace Crypto.BlsPsi2.X86Memory

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (fromReg)

def source (r : GPR) (offset : Val) : Operand := .mem { base := some r, disp := offset }

def load (dst src : GPR) (offset : Val) (bytes : Nat) : Instr :=
  ⟨.mov .q (.reg dst) (source src offset), bytes⟩

def store (dst src : GPR) (offset : Val) (bytes : Nat) : Instr :=
  ⟨.mov .q (source dst offset) (.reg src), bytes⟩

theorem read_step (s : Cpu) (dst src : GPR) (offset : Val) (n : Nat) (live : s.ms = none) :
    step (load dst src offset n) s = {s with
      regs := s.regs.set dst (s.mem.readSize .q (s.regs.get src + offset)), rip := s.rip + BitVec.ofNat 64 n} := by
  simp [load, source, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.readMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Value.writeView_q]

theorem write_step (s : Cpu) (dst src : GPR) (offset : Val) (n : Nat) (live : s.ms = none) :
    step (store dst src offset n) s = {s with
      mem := s.mem.writeSize .q (s.regs.get dst + offset) (s.regs.get src), rip := s.rip + BitVec.ofNat 64 n} := by
  simp [store, source, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.getReg, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip]

theorem lea_reg (s : Cpu) (dst src : GPR) (disp : Val) (len : Nat) (live : s.ms = none) :
    step ⟨.lea .q dst (fromReg src disp), len⟩ s =
      {s with regs := s.regs.set dst (s.regs.get src + disp), rip := s.rip + BitVec.ofNat 64 len} := by
  rw [step_lea _ _ _ live]
  · simp [fromReg, Ea.offset, Value.writeView_q]
  · rfl

end Crypto.BlsPsi2.X86Memory
