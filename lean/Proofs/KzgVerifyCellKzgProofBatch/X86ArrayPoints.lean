import Proofs.KzgVerifyCellKzgProofBatch.X86ArrayStrides
import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.CellChallenge.X86_64 (store_effect)
open Crypto.Kzg.FrMul.X86_64 (imul_low)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Calculate (add_step)

theorem times_effect (s : Cpu) (n : Val) (live : s.ms = none) :
    X86.step (times n) s =
      let t := X86.step (times n) s
      {s with regs := s.regs.set .rdx (s.regs.get .rcx * n), rip := s.rip + 7#64,
              flags := t.flags, oracle := t.oracle} := by
  unfold times
  rw [step_imulr _ _ _ _ live rfl rfl]
  simp only [Cpu.readOperand,Cpu.getReg,Value.trunc_q,Value.writeView_q,imul_low,Bool.false_eq_true,if_false]

theorem advance_effect (s : Cpu) (live : s.ms = none) :
    X86.step advance s =
      {s with regs := s.regs.set .rax (s.regs.get .rax + s.regs.get .rdx)
              rip := s.rip + 3#64
              flags := Flags.add .q (s.regs.get .rax) (s.regs.get .rdx) s.flags} := by
  unfold advance
  rw [add_step _ _ _ _ live rfl]
  simp [Cpu.readOperand,Cpu.getReg,Value.trunc_q]

theorem scaled_effect (s : Cpu) (live : s.ms = none) :
    X86.step scaled s =
      {s with regs := s.regs.set .rax (s.regs.get .rax + s.regs.get .rcx * 8#64)
              rip := s.rip + 4#64} := by
  rw [scaled,step_lea _ _ _ live rfl]
  simp [Ea.offset,Scale.toVal,Value.writeView_q,BitVec.mul_comm]

def pointMemory (s : Cpu) :=
  let m1 := s.mem.writeSize .q (s.regs.get .rsp + 0#64) (s.regs.get .rax)
  let m2 := m1.writeSize .q (s.regs.get .rsp + 8#64) (s.regs.get .rax + (s.regs.get .rcx * 8#64))
  let m3 := m2.writeSize .q (s.regs.get .rsp + 16#64) (s.regs.get .rax + (s.regs.get .rcx * 8#64) + (s.regs.get .rcx * 8#64))
  let m4 := m3.writeSize .q (s.regs.get .rsp + 24#64) (s.regs.get .rax + (s.regs.get .rcx * 8#64) + (s.regs.get .rcx * 8#64) + (s.regs.get .rcx * 144#64))
  let m5 := m4.writeSize .q (s.regs.get .rsp + 32#64) (s.regs.get .rax + (s.regs.get .rcx * 8#64) + (s.regs.get .rcx * 8#64) + (s.regs.get .rcx * 144#64) + (s.regs.get .rcx * 144#64))
  m5

theorem points_effect (s : Cpu) (live : s.ms = none) :
    let t := execute points s
    Keep s t ∧ t.mem = pointMemory s ∧ t.rip = s.rip + 45#64 ∧
    t.regs.get .rcx = s.regs.get .rcx ∧
    t.regs.get .rax = s.regs.get .rax + (s.regs.get .rcx * 8#64) + (s.regs.get .rcx * 8#64) + (s.regs.get .rcx * 144#64) + (s.regs.get .rcx * 144#64) := by
  simp only [execute,points,store,List.foldl_cons,List.foldl_nil]
  simp (disch := exact live) only [store_effect,scaled_effect]
  rw [times_effect _ _ (by exact live)]
  simp (disch := exact live) only [store_effect,advance_effect]
  simp (config := {decide := true}) [Keep,pointMemory,Regs.get_set_ne,BitVec.add_assoc]

#print axioms points_effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Arrays
