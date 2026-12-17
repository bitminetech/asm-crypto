import Proofs.KzgComputeBlobKzgProof.X86Wrapper
import Proofs.ChaCha20.X86XorControl
set_option autoImplicit false
namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute below)

def compareSize : Instr := ⟨.bin .cmp .q (.mem {base := some .r13}) (.reg .rax),4⟩

def capacity (s : Cpu) := s.mem.readSize .q (s.regs.get .r13)

theorem compare_size (s : Cpu) (live : s.ms = none) :
    step compareSize s =
      {s with flags := Flags.sub .q (capacity s) (s.regs.get .rax) s.flags, rip := s.rip + 4#64} := by
  simp [compareSize, capacity, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Ea.addr, Ea.offset, Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.readMem]
  all_goals rfl

theorem capacity_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 166#64) = true)
    (amount : s.regs.get .rax = 2097152) :
    step capacityBranch (step compareSize s) =
      {s with
       flags := Flags.sub .q (capacity s) 2097152 s.flags
       rip := s.rip + if (capacity s).toNat < 2097152 then 166#64 else 10#64} := by
  rw [compare_size s live, capacityBranch, step_jcc _ _ (by exact live)
    (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp only [amount,below,BitVec.add_assoc,show (2097152#64).toNat = 2097152 from rfl]
  split <;> simp_all [Cpu.setRip, BitVec.add_assoc] <;> rfl

theorem status_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 95#64) = true)
    (value : s.regs.get .rax = 0 ∨ s.regs.get .rax = 10) :
    let out := step statusBranch (step testStatus s)
    out.rip = s.rip + (if s.regs.get .rax = 0 then 4#64 else 95#64) ∧
      out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none := by
  have tested : step testStatus s =
      (s.undefBit.2.setFlags (Flags.logic .d (Value.trunc .d (s.regs.get .rax)) s.undefBit.1 s.flags)).setRip
        (s.rip + 2#64) := by
    simp [testStatus,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg]
    all_goals rfl
  dsimp only
  rw [tested,statusBranch,step_jcc _ _ (by exact live)
    (fun _ => by simp only [Cpu.setRip,BitVec.add_assoc];exact target)]
  rcases value with ok | bad <;> simp (config := {decide := true})
    [*,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Cpu.setRip,Cpu.setFlags,
     Cpu.undefBit,BitVec.add_assoc]
  all_goals rfl

theorem invalid_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 157#64) = true)
    (value : s.regs.get .rax = 0 ∨ s.regs.get .rax = 5) :
    let out := step invalidBranch (step testValidate s)
    out.rip = s.rip + (if s.regs.get .rax = 0 then 9#64 else 157#64) ∧
      out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none := by
  have tested : step testValidate s =
      (s.undefBit.2.setFlags (Flags.logic .q (Value.trunc .q (s.regs.get .rax)) s.undefBit.1 s.flags)).setRip
        (s.rip + 3#64) := by
    simp [testValidate,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg]
    all_goals rfl
  dsimp only
  rw [tested,invalidBranch,step_jcc _ _ (by exact live)
    (fun _ => by simp only [Cpu.setRip,BitVec.add_assoc];exact target)]
  rcases value with ok | bad <;> simp (config := {decide := true})
    [*,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Cpu.setRip,Cpu.setFlags,
     Cpu.undefBit,BitVec.add_assoc]
  all_goals rfl

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
