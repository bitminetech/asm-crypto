import Proofs.BlsHashToG2Point.X86Arguments

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3000000
namespace Crypto.BlsHashToG2Point.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def statusTest : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def statusBranch (second : Bool) : Instr := ⟨.jcc .ne (if second then 92 else 116), 2⟩
def rootCheck (second : Bool) := [statusTest,statusBranch second]
def rootTarget (second : Bool) : Val := if second then 97 else 121
def rootAdvance (second : Bool) (status : Val) : Val :=
  if status = 0 then 5 else rootTarget second

theorem root_shape (adx second : Bool) :
    ((code adx).drop (if second then 38 else 33)).take 2 = rootCheck second := by
  cases adx <;> cases second <;> decide +kernel

structure Routed (second : Bool) (s t : Cpu) : Prop where
  pc : t.rip = s.rip + rootAdvance second (s.regs.get .rax)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

theorem route_status (second : Bool) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + rootTarget second) = true) :
    Routed second s (execute (rootCheck second) s) := by
  let mid := step statusTest s
  have facts : mid.rip = s.rip + 3#64 ∧ mid.regs = s.regs ∧ mid.mem = s.mem ∧ mid.ms = none ∧
      Cc.ne.eval mid.flags = !(s.regs.get .rax == 0#64) ∧ Cc.e.eval mid.flags = (s.regs.get .rax == 0#64) := by
    simp [mid, statusTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic,
      Flags.fromResult, Value.isZero, Value.trunc_q, Oracle.draw]
  obtain ⟨pos, regs, mem, alive, ne, eq⟩ := facts
  change Routed second s (step (statusBranch second) mid)
  have taken : canonical (mid.rip + (2#64 + (if second then 92#64 else 116#64))) = true := by
    rw [pos,BitVec.add_assoc]
    cases second <;> exact target
  by_cases zero : s.regs.get .rax = 0#64
  · have transition : step (statusBranch second) mid = {mid with rip := mid.rip + 2#64} := by
      simp [statusBranch,step,Cpu.stopped,alive,ne,zero,Cpu.setRip,Op.lockIllegal]
    rw [transition]
    refine ⟨?_,regs,mem,alive⟩
    simp [rootAdvance,zero,pos,BitVec.add_assoc]
  · have transition : step (statusBranch second) mid =
        {mid with rip := mid.rip + (2#64 + (if second then 92#64 else 116#64))} := by
      cases second <;> simp [statusBranch,step,Cpu.stopped,alive,ne,zero,Cpu.setRipChecked,
        Op.lockIllegal,BitVec.add_assoc] at taken ⊢ <;> simp [taken]
    rw [transition]
    refine ⟨?_,regs,mem,alive⟩
    cases second <;> simp [rootAdvance,rootTarget,zero,pos,BitVec.add_assoc]

#print axioms root_shape
#print axioms route_status

end Crypto.BlsHashToG2Point.X86_64
