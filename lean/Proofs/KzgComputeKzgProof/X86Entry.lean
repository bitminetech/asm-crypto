import Proofs.KzgComputeKzgProof.X86Control
import Proofs.KzgRootsOfUnity.Qualified.X86CallArgs

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.ComputeKzgProof.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrInverse.X86_64 (framed framed_pc frame_effect)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (nearCall)

open Crypto.Poly1305.X86_64 (step_add_operand)
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def scale : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 13),4⟩
def stash := [move .rbx .rdi,move .rbp .rsi,move .r12 .rdx,move .r13 .rcx,move .r14 .r8,move .r15 .r9,⟨.mov .q (.reg .rax) (.imm 0),7⟩,scale,
  ⟨.bin .add .q (.reg .rax) (.imm 2097152),6⟩]

theorem scaled (s : Cpu) (live : s.ms = none) :
    let t := step scale s
    t.regs = s.regs.set .rax (s.regs.get .rax <<< 13) ∧ t.rip = s.rip + 4#64 ∧ t.mem = s.mem ∧ t.ms = none := by
  simp (config := {decide := true}) [scale,step,Cpu.stopped,live,Op.lockIllegal,
    Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,
    Cpu.setFlags,Cpu.undefBit,Flags.shiftCount,Value.writeView,Value.trunc_q]

theorem stash_effect (s : Cpu) (live : s.ms = none) :
    let t := execute stash s
    t.regs = ((((((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set .r12 (s.regs.get .rdx)).set .r13 (s.regs.get .rcx)).set .r14 (s.regs.get .r8)).set .r15 (s.regs.get .r9)).set .rax 2097152 ∧
    t.rip = s.rip + 35#64 ∧ t.mem = s.mem ∧ t.ms = none := by
  let u := execute [move .rbx .rdi,move .rbp .rsi,move .r12 .rdx,move .r13 .rcx,move .r14 .r8,move .r15 .r9,⟨.mov .q (.reg .rax) (.imm 0),7⟩] s
  have moved : u = {s with
      regs := ((((((s.regs.set .rbx (s.regs.get .rdi)).set .rbp (s.regs.get .rsi)).set .r12 (s.regs.get .rdx)).set .r13 (s.regs.get .rcx)).set .r14 (s.regs.get .r8)).set .r15 (s.regs.get .r9)).set .rax 0
      rip := s.rip + 25#64} := by
    simp only [u,execute,List.foldl_cons,List.foldl_nil]
    rw [move_effect _ .rbx _ live,move_effect _ .rbp _ (by exact live),move_effect _ .r12 _ (by exact live),move_effect _ .r13 _ (by exact live),move_effect _ .r14 _ (by exact live),move_effect _ .r15 _ (by exact live),step_mov_reg_imm _ _ _ (by exact live)]
    simp (config := {decide := true}) [Regs.get_set_ne,BitVec.add_assoc]
    all_goals rfl
  obtain ⟨regs,pc,mem,ok⟩ := scaled u (by rw [moved];exact live)
  have finish : execute stash s = step ⟨.bin .add .q (.reg .rax) (.imm 2097152),6⟩ (step scale u) := rfl
  rw [finish,step_add_operand _ _ _ _ ok rfl]
  simp only [Cpu.readOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,regs,pc,mem,ok,BitVec.add_assoc]
  simp [moved,Regs.set_set_same,Poly1305.addWord,live,BitVec.add_assoc]
  all_goals rfl


def saved (s : Cpu) := execute stash (framed s)

theorem saved_facts (s : Cpu) (live : s.ms = none) :
    (saved s).regs = (((((((framed s).regs.set .rbx ((framed s).regs.get .rdi)).set .rbp ((framed s).regs.get .rsi)).set .r12
      ((framed s).regs.get .rdx)).set .r13 ((framed s).regs.get .rcx)).set .r14 ((framed s).regs.get .r8)).set .r15 ((framed s).regs.get .r9)).set .rax 2097152 ∧
    (saved s).rip = s.rip + 49#64 ∧ (saved s).mem = (framed s).mem ∧ (saved s).ms = none := by
  obtain ⟨regs,pc,mem,ok⟩ := stash_effect (framed s) live
  rw [framed_pc,BitVec.add_assoc] at pc
  exact ⟨regs,pc,mem,ok⟩

def tested (s : Cpu) : Cpu :=
  {saved s with flags := Flags.sub .q (capacity (saved s)) 2097152 (saved s).flags
                rip := s.rip + if (capacity (saved s)).toNat < 2097152 then 194#64 else 59#64}

theorem enter_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 194#64) = true) :
    execute (enterCode ++ [capacityBranch]) s = tested s := by
  obtain ⟨regs,pc,_,ok⟩ := saved_facts s live
  change execute (Crypto.Kzg.FrInverse.X86_64.inverseFrame ++
    (stash ++ [compareSize,capacityBranch])) s = _
  rw [execute_append,frame_effect _ live,execute_append]
  change step capacityBranch (step compareSize (saved s)) = _
  rw [capacity_effect _ ok (by rw [pc,BitVec.add_assoc];exact target)
     (by rw [regs,Regs.get_set_same])]
  simp only [tested,pc,BitVec.add_assoc]
  split <;> rfl
end Crypto.Kzg.ComputeKzgProof.X86_64
