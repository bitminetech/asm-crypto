import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Capacity

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)

private theorem cmp_ne (a b : Val) (f : Flags) :
    Cc.ne.eval (Flags.sub .q a b f) = decide (a ≠ b) := by
  simp only [Cc.eval,Flags.sub,Flags.fromResult,Value.isZero,Flags.subResult,Value.trunc_q]
  have zero : a - b = 0#64 ↔ a = b := by
    constructor
    · intro h
      calc a = (a - b) + b := (BitVec.sub_add_cancel a b).symm
        _ = b := by rw [h, BitVec.zero_add]
    · rintro rfl
      exact BitVec.sub_self _
  apply Bool.eq_iff_iff.mpr
  simp [zero]

def lengthState (s : Cpu) (value : Val) (same bad : Val) :=
  { s with
    flags := Flags.sub .q value (s.regs.get .rax) s.flags
    rip := s.rip + if value = s.regs.get .rax then same else bad }

theorem matchA_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 442#64) = true) :
    execute ((sizeA.drop 2) ++ matchA) s =
      lengthState s (s.mem.readSize .q (s.regs.get .r12 + 16#64)) 11#64 442#64 := by
  have cmp : step ⟨.bin .cmp .q (.mem (fromReg .r12 16#64)) (.reg .rax),5⟩ s =
      {s with
        flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .r12 + 16#64)) (s.regs.get .rax) s.flags
        rip := s.rip + 5#64} := by
    simp [fromReg,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.readMem]
  simp only [sizeA_bytes,sizeAOps,matchA_bytes,matchAOps,List.drop_succ_cons,List.drop_zero,List.cons_append,
    List.nil_append,execute,List.foldl_cons,List.foldl_nil]
  rw [cmp,step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp only [cmp_ne,lengthState,BitVec.add_assoc]
  split <;> simp_all

theorem matchB_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 431#64) = true) :
    execute (sizeB ++ matchB) s =
      lengthState s (s.mem.readSize .q (s.regs.get .r13 + 16#64)) 10#64 431#64 := by
  have cmp : step ⟨.bin .cmp .q (.mem (fromReg .r13 16#64)) (.reg .rax),4⟩ s =
      {s with
        flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .r13 + 16#64)) (s.regs.get .rax) s.flags
        rip := s.rip + 4#64} := by
    simp [fromReg,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.readMem]
  simp only [sizeB_bytes,sizeBOps,matchB_bytes,matchBOps,List.cons_append,
    List.nil_append,execute,List.foldl_cons,List.foldl_nil]
  rw [cmp,step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp only [cmp_ne,lengthState,BitVec.add_assoc]
  split <;> simp_all

theorem matchC_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 421#64) = true) :
    execute (sizeC ++ matchC) s =
      lengthState s (s.mem.readSize .q (s.regs.get .r14 + 16#64)) 10#64 421#64 := by
  have cmp : step ⟨.bin .cmp .q (.mem (fromReg .r14 16#64)) (.reg .rax),4⟩ s =
      {s with
        flags := Flags.sub .q (s.mem.readSize .q (s.regs.get .r14 + 16#64)) (s.regs.get .rax) s.flags
        rip := s.rip + 4#64} := by
    simp [fromReg,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.readMem]
  simp only [sizeC_bytes,sizeCOps,matchC_bytes,matchCOps,List.cons_append,
    List.nil_append,execute,List.foldl_cons,List.foldl_nil]
  rw [cmp,step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp only [cmp_ne,lengthState,BitVec.add_assoc]
  split <;> simp_all

#print axioms matchA_effect
#print axioms matchB_effect
#print axioms matchC_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
