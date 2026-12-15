import Proofs.BlsG2Add.X86SelectStep

set_option autoImplicit false
set_option maxRecDepth 18000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

def bump : Instr := ⟨.bin .add .q (.reg .rcx) (.imm 8),4⟩
def limit : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 288),7⟩
def branch : Instr := ⟨.jcc .ne (-79#64),2⟩

private theorem bump_effect (s : Cpu) (live : s.ms = none) :
    (step bump s).regs.get .rcx = s.regs.get .rcx+8#64 ∧
    (∀ r ≠ .rcx, (step bump s).regs.get r = s.regs.get r) ∧
    (step bump s).mem = s.mem ∧ (step bump s).ms = none ∧ (step bump s).rip = s.rip+4#64 := by
  simp [bump,step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,Cpu.readOperand,Cpu.writeOperand,
    Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Value.trunc_q,Value.writeView_q,Regs.get_set_same,wellFormed2,Operand.isMem,Flags.addResult]
  intro r other
  exact Regs.get_set_ne _ _ _ _ (Ne.symm other)

structure Latch (s out : Cpu) : Prop where
  pc : out.rip = if s.regs.get .rcx+8#64 = 288#64 then s.rip+13#64 else s.rip-66#64
  index : out.regs.get .rcx = s.regs.get .rcx+8#64
  registers (r : GPR) : r ≠ .rcx → out.regs.get r = s.regs.get r
  memory : out.mem = s.mem
  live : out.ms = none

theorem latch_effect (s : Cpu) (live : s.ms = none) (valid : canonical (s.rip-66#64) = true) :
    Latch s (execute selectTail s) := by
  let next := step bump s
  let tested := step limit next
  obtain ⟨index,keep,mem,running,loc⟩ := bump_effect s live
  have cmpEffect : tested = _ := step_cmp_reg_imm (s := next) (len := 7) .q .rcx 288 running
  have testedPC : tested.rip = s.rip+11#64 := by rw [cmpEffect,loc,BitVec.add_assoc]; rfl
  have testedLive : tested.ms = none := by rw [cmpEffect]; exact running
  have zf : tested.flags.zf = (s.regs.get .rcx+8#64 == 288#64) := by
    rw [cmpEffect]
    simp [Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Cpu.getReg,Value.trunc_q,index]
    rw [show next.regs.get .rcx = _ from index]
    bv_omega
  have target : tested.rip+2#64+(-79#64) = s.rip-66#64 := by
    rw [testedPC,BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have nextPC : tested.rip+2#64 = s.rip+13#64 := by
    rw [testedPC,BitVec.add_assoc]
    rfl
  have stepBranch := step_jcc (s := tested) (len := 2) .ne (-79#64) testedLive (fun _ => by rw [target]; exact valid)
  change Latch s (step branch tested)
  rw [branch,stepBranch]
  refine ⟨?_,?_,?_,?_,testedLive⟩
  · change (if Cc.ne.eval tested.flags then tested.rip+2#64+(-79#64) else tested.rip+2#64) = _
    rw [target,nextPC]
    simp [Cc.eval,zf]
  · change tested.regs.get .rcx = _
    rw [cmpEffect]
    exact index
  · intro r other
    change tested.regs.get r = _
    rw [cmpEffect]
    exact keep r other
  · change tested.mem = _
    rw [cmpEffect]
    exact mem

structure SelectedStep (s out : Cpu) : Prop where
  memory : out.mem = s.mem.writeSize .q (atWord s .r12 0) (selectedWordAt s)
  index : out.regs.get .rcx = s.regs.get .rcx+8#64
  kept (r : GPR) : r ≠ .rax → r ≠ .rdx → r ≠ .rcx → out.regs.get r = s.regs.get r
  live : out.ms = none
  pc : out.rip = if s.regs.get .rcx+8#64 = 288#64 then s.rip+79#64 else s.rip

theorem selection_step (s : Cpu) (live : s.ms = none) (valid : canonical s.rip = true) :
    SelectedStep s (execute selectCycle s) := by
  let front := execute selectFront s
  have body := selection_body s live
  have here : front.rip-66#64 = s.rip := by
    change (execute selectFront s).rip-66#64 = _
    rw [body.pc,BitVec.add_sub_cancel]
  have tail := latch_effect front body.live (here.symm ▸ valid)
  have idx : front.regs.get .rcx = s.regs.get .rcx := body.kept .rcx (by decide) (by decide)
  rw [select_parts,execute_append]
  refine ⟨tail.memory.trans body.memory,tail.index.trans (congrArg (·+8#64) idx),
    fun r a b c => (tail.registers r c).trans (body.kept r a b),tail.live,?_⟩
  rw [tail.pc,idx,here,show front.rip = _ from body.pc,BitVec.add_assoc]
  rfl

end Crypto.BlsG2Add.X86_64
