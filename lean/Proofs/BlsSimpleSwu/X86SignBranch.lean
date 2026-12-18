import Proofs.BlsSimpleSwu.X86CheckedFragments
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.BlsSimpleSwu.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)

def signMove : Instr := ⟨.mov .q (.reg .rax) (.mem (fromReg .rsp 864)), 8⟩
def signCompare : Instr := ⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rsp 872)), 8⟩
def signBranch : Instr := ⟨.jcc .e 21, 2⟩

theorem sign_code : signTest = [signMove, signCompare, signBranch] := by decide +kernel

theorem sign_move (s : Cpu) (live : s.ms = none) :
    step signMove s = {s with rip := s.rip + 8#64, regs := s.regs.set .rax (s.mem.readSize .q (s.regs.get .rsp + 864#64))} := by
  simp [signMove, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.writeOperand, Cpu.readOperand, Cpu.setReg,
    Cpu.setRip, Cpu.readMem, fromReg, Ea.addr, Ea.offset, Value.writeView_q]

structure SignRouted (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if s.regs.get .rax = s.mem.readSize .q (s.regs.get .rsp + 872#64)
    then 31#64 else 10#64)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

theorem route_sign (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 31#64) = true) :
    SignRouted s (execute [signCompare, signBranch] s) := by
  let mid := step signCompare s
  have facts : mid.rip = s.rip + 8#64 ∧ mid.regs = s.regs ∧ mid.mem = s.mem ∧ mid.ms = none ∧
      Cc.e.eval mid.flags = (s.regs.get .rax == s.mem.readSize .q (s.regs.get .rsp + 872#64)) := by
    simp [mid, signCompare, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Cc.eval,
      Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero, Value.trunc_q, fromReg,
      Ea.addr, Ea.offset]
    bv_omega
  obtain ⟨pos, regs, mem, alive, flag⟩ := facts
  have branchTarget : canonical (mid.rip + (2#64 + 21#64)) = true := by
    have same : mid.rip + (2#64 + 21#64) = s.rip + 31#64 := by rw [pos]; bv_omega
    rw [same]; exact target
  have branchTarget' : canonical (mid.rip + 23#64) = true := by simpa using branchTarget
  change SignRouted s (step signBranch mid)
  by_cases same : s.regs.get .rax = s.mem.readSize .q (s.regs.get .rsp + 872#64)
  · have transition : step signBranch mid = {mid with rip := mid.rip + (2#64 + 21#64)} := by
      simp [signBranch, step, Cpu.stopped, alive, flag, same, Cpu.setRipChecked, Op.lockIllegal, branchTarget', BitVec.add_assoc]
    rw [transition]
    refine ⟨?_, regs, mem, alive⟩
    simp [same, pos, BitVec.add_assoc]
  · have transition : step signBranch mid = {mid with rip := mid.rip + 2#64} := by
      simp [signBranch, step, Cpu.stopped, alive, flag, same, Cpu.setRip, Op.lockIllegal]
    rw [transition]
    refine ⟨?_, regs, mem, alive⟩
    simp [same, pos, BitVec.add_assoc]

#print axioms sign_code
#print axioms sign_move
#print axioms route_sign

end Crypto.BlsSimpleSwu.X86_64
