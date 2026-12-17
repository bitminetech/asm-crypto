import Proofs.KzgChallenge.X86Setup
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Bounds

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

def counter (s : Cpu) := s.regs.get .rsp + 16#64

def increment (s : Cpu) (back : Val) : Cpu :=
  let old := s.mem.readSize .q (counter s)
  { s with
    rip := s.rip + back
    flags := Flags.add .q old 1#64 s.flags
    mem := s.mem.writeSize .q (counter s) (old+1#64) }

def nextIndex (s : Cpu) (back : Val) : Cpu :=
  { s with
    rip := s.rip + back
    flags := Flags.add .q (s.regs.get .rax) 1#64 s.flags
    regs := s.regs.set .rax (s.regs.get .rax + 1#64) }

private theorem inc_effect (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .add .q (.mem (fromReg .rsp 16#64)) (.imm 1#64),6⟩ s = increment s 6#64 := by
  simp [step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.writeOperand,Cpu.setRip,Cpu.setFlags,
    Cpu.readMem,Cpu.writeMem,increment,counter,fromReg,Ea.addr,Ea.offset,Value.trunc_q,Flags.addResult]

theorem startIndex_effect (s : Cpu) (live : s.ms = none) :
    let u := execute startIndex s
    u.rip = s.rip + 2#64 ∧ u.regs = s.regs.set .rax 0 ∧ u.mem = s.mem ∧ u.ms = none ∧
      u.flags.df = s.flags.df := by
  simp only [startIndex_bytes,startIndexOps,execute,List.foldl_nil,List.foldl_cons]
  rw [step_xor_reg_reg _ _ _ live]
  simp (config := {decide := true}) [live,Flags.logic,Flags.fromResult,Value.writeView]
  rfl

theorem startProof_effect (s : Cpu) (live : s.ms = none) :
    execute startProof s = {s with mem := s.mem.writeSize .q (counter s) 0, rip := s.rip + 9#64} := by
  rw [startProof_bytes]
  exact store_imm_q s .rsp 16 0 9 live

theorem startCell_effect (s : Cpu) (live : s.ms = none) :
    execute startCell s = {s with mem := s.mem.writeSize .q (counter s) 0, rip := s.rip + 9#64} := by
  rw [startCell_bytes]
  exact store_imm_q s .rsp 16 0 9 live

theorem commit_advance (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-44#64)) = true) :
    execute (commitNext ++ commitBack) s = increment s (-44#64) := by
  simp only [commitNext_bytes,commitBack_bytes,commitNextOps,commitBackOps,List.cons_append,List.nil_append,
    execute,List.foldl_nil,List.foldl_cons]
  rw [inc_effect s live,step_jmp_rel _ (by exact live) (by simp only [increment,BitVec.add_assoc];exact target)]
  simp only [increment,BitVec.add_assoc]
  rfl

theorem index_advance (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-22#64)) = true) :
    execute (indexNext ++ indexBack) s = nextIndex s (-22#64) := by
  simp only [indexNext_bytes,indexBack_bytes,indexNextOps,indexBackOps,List.cons_append,List.nil_append,
    execute,List.foldl_nil,List.foldl_cons]
  have inc : step ⟨.bin .add .q (.reg .rax) (.imm 1#64),4⟩ s = nextIndex s 4#64 := by
    simp [step,Cpu.stopped,live,wellFormed2,Operand.isMem,Cpu.readOperand,Cpu.getReg,Cpu.setRip,Cpu.setFlags,Cpu.setReg,
      Cpu.writeOperand,nextIndex,Value.trunc_q,Value.writeView_q,Flags.addResult]
  rw [inc,step_jmp_rel _ (by exact live) (by simp only [nextIndex,BitVec.add_assoc];exact target)]
  simp only [nextIndex,BitVec.add_assoc]
  rfl

theorem proof_advance (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-37#64)) = true) :
    execute (proofNext ++ proofBack) s = increment s (-37#64) := by
  simp only [proofNext_bytes,proofBack_bytes,proofNextOps,proofBackOps,List.cons_append,List.nil_append,
    execute,List.foldl_nil,List.foldl_cons]
  rw [inc_effect s live,step_jmp_rel _ (by exact live) (by simp only [increment,BitVec.add_assoc];exact target)]
  simp only [increment,BitVec.add_assoc]
  rfl

theorem cell_advance (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-46#64)) = true) :
    execute (cellNext ++ cellBack) s = increment s (-46#64) := by
  simp only [cellNext_bytes,cellBack_bytes,cellNextOps,cellBackOps,List.cons_append,List.nil_append,
    execute,List.foldl_nil,List.foldl_cons]
  rw [inc_effect s live,step_jmp_rel _ (by exact live) (by simp only [increment,BitVec.add_assoc];exact target)]
  simp only [increment,BitVec.add_assoc]
  rfl

#print axioms commit_advance
#print axioms index_advance
#print axioms proof_advance
#print axioms cell_advance
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
