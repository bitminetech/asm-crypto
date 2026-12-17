import Proofs.BlsG2Uncompress.X86Layout

set_option maxRecDepth 30000

namespace Crypto.BlsG2Uncompress.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

inductive StatusSite where
  | tail | parseHigh | parseLow | sqrt

def StatusSite.offset : StatusSite → Nat
  | .tail => 0x7f
  | .parseHigh => 0x283
  | .parseLow => 0x29d
  | .sqrt => 0x2fe

def StatusSite.displacement : StatusSite → Val
  | .tail => 0x53b
  | .parseHigh => 0x337
  | .parseLow => 0x31d
  | .sqrt => 0x2bc

def statusTest : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def StatusSite.branch (site : StatusSite) : Instr := ⟨.jcc .ne site.displacement, 6⟩

theorem status_code (adx : Bool) (site : StatusSite) :
    instructionAt adx site.offset = some statusTest ∧ instructionAt adx (site.offset + 3) = some site.branch := by
  cases adx <;> cases site <;> decide +kernel

theorem reject_target (site : StatusSite) :
    BitVec.ofNat 64 site.offset + 9#64 + site.displacement = 0x5c3#64 := by
  cases site <;> decide +kernel

structure Routed (site : StatusSite) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if s.regs.get .rax = 0 then 9#64 else 9#64 + site.displacement)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

theorem route_status (site : StatusSite) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 9#64 + site.displacement) = true) :
    Routed site s (execute [statusTest, site.branch] s) := by
  let mid := step statusTest s
  have facts : mid.rip = s.rip + 3#64 ∧ mid.regs = s.regs ∧ mid.mem = s.mem ∧ mid.ms = none ∧
      Cc.ne.eval mid.flags = !(s.regs.get .rax == 0#64) := by
    simp [mid, statusTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic,
      Flags.fromResult, Value.isZero, Value.trunc_q, Oracle.draw]
  obtain ⟨pos, regs, mem, alive, flag⟩ := facts
  have branchTarget : canonical (mid.rip + (6#64 + site.displacement)) = true := by
    have same : mid.rip + (6#64 + site.displacement) = s.rip + 9#64 + site.displacement := by
      rw [pos]; bv_omega
    rw [same]; exact target
  change Routed site s (step site.branch mid)
  by_cases zero : s.regs.get .rax = 0#64
  · have transition : step site.branch mid = {mid with rip := mid.rip + 6#64} := by
      simp [StatusSite.branch, step, Cpu.stopped, alive, flag, zero, Cpu.setRip, Op.lockIllegal]
    rw [transition]
    refine ⟨?_, regs, mem, alive⟩
    simp [zero, pos, BitVec.add_assoc]
  · have transition : step site.branch mid = {mid with rip := mid.rip + (6#64 + site.displacement)} := by
      simp [StatusSite.branch, step, Cpu.stopped, alive, flag, zero, Cpu.setRipChecked, Op.lockIllegal, branchTarget, BitVec.add_assoc]
    rw [transition]
    refine ⟨?_, regs, mem, alive⟩
    rw [pos]
    simp [zero, BitVec.add_assoc]
    bv_omega

#print axioms status_code
#print axioms reject_target
#print axioms route_status

end Crypto.BlsG2Uncompress.X86_64
