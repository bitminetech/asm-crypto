import Proofs.KzgBatchInverse.X86Capture
namespace Crypto.Kzg.BatchInverse.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute)
set_option maxRecDepth 18000
set_option maxHeartbeats 900000

theorem gate_bytes :
    gate = [⟨.bin .cmp .q (.reg .r13) (.reg .r12),3⟩,⟨.jcc .ae 130,6⟩] ∧
    backGate = [⟨.bin .test .q (.reg .r13) (.reg .r13),3⟩,⟨.jcc .e 166#64,6⟩] := by decide +kernel

theorem cmp_effect (s : Cpu) (a b : GPR) (live : s.ms = none) :
    step ⟨.bin .cmp .q (.reg a) (.reg b), 3⟩ s =
      {s with flags := Flags.sub .q (s.regs.get a) (s.regs.get b) s.flags, rip := s.rip + 3#64} := by
  simp [step,Cpu.stopped,live,Cpu.readOperand,Cpu.getReg,Cpu.setFlags,Cpu.setRip,wellFormed2,Operand.isMem]

theorem end_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 139#64) = true) :
    let t := execute gate s
    t.rip = s.rip + (if s.regs.get .r13 < s.regs.get .r12 then 9#64 else 139#64) ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none := by
  rw [gate_bytes.1]
  simp only [execute,List.foldl_cons,List.foldl_nil,cmp_effect _ _ _ live]
  rw [step_jcc _ _ (by exact live) (fun _ => by
    change canonical (s.rip + 3#64 + 6#64 + 130#64) = true
    simpa only [BitVec.add_assoc] using target)]
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,BitVec.lt_def,BitVec.add_assoc,live]
  split <;> simp_all

structure EmptyBranch (s t : Cpu) : Prop where
  pc : t.rip = s.rip + if s.regs.get .r13 = 0#64 then 175#64 else 9#64
  regs : t.regs = s.regs
  mem : t.mem = s.mem
  live : t.ms = none

def countTested (s : Cpu) : Cpu :=
  {s with flags := Flags.logic .q (s.regs.get .r13) s.oracle.draw.1 s.flags
          oracle := s.oracle.draw.2
          rip := s.rip + 3#64}

theorem count_test (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg .r13) (.reg .r13),3⟩ s = countTested s := by
  simp [countTested, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,Value.trunc]
  congr 1
  bv_kernel

theorem empty_branch (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 175#64) = true) :
    EmptyBranch s (execute backGate s) := by
  have pc : (countTested s).rip + 6#64 + 166#64 = s.rip + 175#64 := by
    simp only [countTested,BitVec.add_assoc]; rfl
  simp only [gate_bytes.2,execute,List.foldl_cons,List.foldl_nil,count_test _ live]
  rw [step_jcc _ _ (show (countTested s).ms = none from live) (by intro _; rwa [pc])]
  have condition : Cc.e.eval (countTested s).flags = (s.regs.get .r13 == 0#64) := by
    simp [countTested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask]
    bv_kernel
  rw [condition]
  refine ⟨?_,rfl,rfl,live⟩
  change (if (s.regs.get .r13 == 0#64) then (countTested s).rip + 6#64 + 166#64
    else (countTested s).rip + 6#64) = _
  rw [pc]
  by_cases h : s.regs.get .r13 = 0#64 <;> simp [h,countTested,BitVec.add_assoc]

end Crypto.Kzg.BatchInverse.X86_64
