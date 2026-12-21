import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs
import Proofs.KzgVerifyCellKzgProofBatch.X86SearchControl
import Proofs.KzgVerifyCellKzgProofBatch.X86ArrayStrides

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search.Block

open X86
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate (add_step)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)

def slot (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp) + cursor s * 8#64
def destination (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 8#64) + row s * 8#64

theorem fetch_effect (s : Cpu) (live : s.ms = none) :
    let t := out .fetch s
    t.rip = s.rip + 8#64 ∧ Arrays.Keep s t ∧
    t.mem = s.mem ∧
    second t = second s ∧ first t = s.mem.readSize .q (slot s) := by
  simp only [out,ops,execute,List.foldl_cons,List.foldl_nil,element]
  rw [load_word_effect _ _ _ _ _ (by exact live),
    step_mov_reg_mem _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [second,Arrays.Keep,slot,first,cursor,
    Value.writeView_q,
    Ea.addr,Ea.offset,Regs.get_set_ne,Scale.toVal,BitVec.add_assoc]

theorem insert_effect (s : Cpu) (live : s.ms = none) :
    let t := out .insert s
    t.rip = s.rip + 17#64 ∧ Arrays.Keep s t ∧
    t.mem = (s.mem.writeSize .q (slot s) (second s)).writeSize .q (s.regs.get .rsp + 88#64) (cursor s + 1) ∧
    second t = second s := by
  simp only [out,ops,execute,List.foldl_cons,List.foldl_nil,element]
  rw [load_word_effect _ _ _ _ _ (by exact live),
    step_mov_mem_reg _ _ .rdi (by exact live) rfl,
    add_step _ _ _ _ (by exact live) rfl,
    step_mov_mem_reg _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [second,Arrays.Keep,slot,cursor,
    Cpu.readOperand,Cpu.getReg,Value.trunc_q,
    Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,Scale.toVal,BitVec.add_assoc]

theorem publish_effect (s : Cpu) (live : s.ms = none) :
    let t := out .publish s
    t.rip = s.rip + 19#64 ∧ Arrays.Keep s t ∧
    t.mem = s.mem.writeSize .q (destination s) (index s) ∧
    second t = second s := by
  simp only [out,ops,execute,List.foldl_cons,List.foldl_nil,element]
  simp (disch := exact live) only [load_word_effect]
  rw [step_mov_mem_reg _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [second,Arrays.Keep,destination,row,index,addr,
    Cpu.getReg,Value.trunc_q,
    Ea.addr,Ea.offset,Regs.get_set_ne,Scale.toVal,BitVec.add_assoc]

theorem reset_effect (s : Cpu) (live : s.ms = none) :
    let t := out .reset s
    t.rip = s.rip + 12#64 ∧ Arrays.Keep s t ∧
    t.mem = s.mem.writeSize .q (addr s) 0 ∧
    second t = second s + s.regs.get .rbp := by
  simp only [out,ops,execute,List.foldl_cons,List.foldl_nil]
  rw [add_step _ _ _ _ (by exact live) rfl]
  simp (config := {decide := true}) [second,Arrays.Keep,addr,X86.step,Cpu.stopped,live,Cpu.writeOperand,Cpu.setRip,
    Cpu.readOperand,Cpu.writeMem,Cpu.getReg,Value.trunc_q,
    Ea.addr,Ea.offset,fromReg,Regs.get_set_ne,BitVec.add_assoc]

theorem advance_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-139#64)) = true) :
    let t := out .advance s
    t.rip = s.rip + (-139#64) ∧ Arrays.Keep s t ∧
    t.mem = s.mem.writeSize .q (addr s) (index s + 1) ∧
    second t = second s := by
  have h : out .advance s = _ := advance s live target
  rw [h,increased s live]
  simp [Arrays.Keep,second]

#print axioms fetch_effect
#print axioms insert_effect
#print axioms publish_effect
#print axioms reset_effect
#print axioms advance_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search.Block
