import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Capacity

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)

private theorem above_eq (x y : Val) (flags : Flags) :
    Cc.ae.eval (Flags.sub .q x y flags) = !decide (x.toNat < y.toNat) := by
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]

def boundState (s : Cpu) (a b : Val) (go stop : Val) :=
  { s with
    flags := Flags.sub .q a b s.flags
    rip := s.rip + if a.toNat < b.toNat then go else stop }

theorem commitExit_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 47#64) = true) :
    execute ((commitTest.drop 1) ++ commitExit) s =
      boundState s (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsp)) 6#64 47#64 := by
  have cmp : step ⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rsp 0#64)),4⟩ s =
      {s with
        flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsp)) s.flags
        rip := s.rip + 4#64} := by
    simp [fromReg,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.readMem]
  simp only [commitTest_bytes,commitTestOps,commitExit_bytes,commitExitOps,List.drop_succ_cons,List.drop_zero,List.cons_append,
    List.nil_append,execute,List.foldl_cons,List.foldl_nil]
  rw [cmp,step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp only [above_eq,boundState,BitVec.add_assoc]
  split <;> simp_all

theorem indexExit_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 28#64) = true) :
    execute (indexTest ++ indexExit) s =
      boundState s (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsp + 8#64)) 7#64 28#64 := by
  have cmp : step ⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rsp 8#64)),5⟩ s =
      {s with
        flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsp + 8#64)) s.flags
        rip := s.rip + 5#64} := by
    simp [fromReg,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.readMem]
  simp only [indexTest_bytes,indexTestOps,indexExit_bytes,indexExitOps,List.cons_append,
    List.nil_append,execute,List.foldl_cons,List.foldl_nil]
  rw [cmp,step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp only [above_eq,boundState,BitVec.add_assoc]
  split <;> simp_all

theorem proofExit_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 40#64) = true) :
    execute ((proofTest.drop 1) ++ proofExit) s =
      boundState s (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsp + 8#64)) 7#64 40#64 := by
  have cmp : step ⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rsp 8#64)),5⟩ s =
      {s with
        flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsp + 8#64)) s.flags
        rip := s.rip + 5#64} := by
    simp [fromReg,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.readMem]
  simp only [proofTest_bytes,proofTestOps,proofExit_bytes,proofExitOps,List.drop_succ_cons,List.drop_zero,List.cons_append,
    List.nil_append,execute,List.foldl_cons,List.foldl_nil]
  rw [cmp,step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp only [above_eq,boundState,BitVec.add_assoc]
  split <;> simp_all

theorem cellExit_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 49#64) = true) :
    execute ((cellTest.drop 1) ++ cellExit) s =
      boundState s (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsp + 8#64)) 7#64 49#64 := by
  have cmp : step ⟨.bin .cmp .q (.reg .rax) (.mem (fromReg .rsp 8#64)),5⟩ s =
      {s with
        flags := Flags.sub .q (s.regs.get .rax) (s.mem.readSize .q (s.regs.get .rsp + 8#64)) s.flags
        rip := s.rip + 5#64} := by
    simp [fromReg,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.readMem]
  simp only [cellTest_bytes,cellTestOps,cellExit_bytes,cellExitOps,List.drop_succ_cons,List.drop_zero,List.cons_append,
    List.nil_append,execute,List.foldl_cons,List.foldl_nil]
  rw [cmp,step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp only [above_eq,boundState,BitVec.add_assoc]
  split <;> simp_all

theorem indexBad_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 297#64) = true) :
    execute ((readIndex.drop 1) ++ indexBad) s =
      boundState s (s.regs.get .rcx) (s.mem.readSize .q (s.regs.get .rsp)) 10#64 297#64 := by
  have cmp : step ⟨.bin .cmp .q (.reg .rcx) (.mem (fromReg .rsp 0#64)),4⟩ s =
      {s with
        flags := Flags.sub .q (s.regs.get .rcx) (s.mem.readSize .q (s.regs.get .rsp)) s.flags
        rip := s.rip + 4#64} := by
    simp [fromReg,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.readMem]
  simp only [readIndex_bytes,readIndexOps,indexBad_bytes,indexBadOps,List.drop_succ_cons,List.drop_zero,List.cons_append,
    List.nil_append,execute,List.foldl_cons,List.foldl_nil]
  rw [cmp,step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp only [above_eq,boundState,BitVec.add_assoc]
  split <;> simp_all

#print axioms commitExit_effect
#print axioms indexExit_effect
#print axioms proofExit_effect
#print axioms cellExit_effect
#print axioms indexBad_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
