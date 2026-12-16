import Proofs.KzgComputeChallenge.X86Wrapper
import Proofs.ChaCha20.X86XorControl
set_option autoImplicit false
namespace Crypto.Kzg.ComputeChallenge.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute below)

def compareSize : Instr := ⟨.bin .cmp .q (.mem {base := some .r12}) (.reg .rax),4⟩

def capacity (s : Cpu) := s.mem.readSize .q (s.regs.get .r12)

theorem compare_size (s : Cpu) (live : s.ms = none) :
    step compareSize s =
      {s with flags := Flags.sub .q (capacity s) (s.regs.get .rax) s.flags, rip := s.rip + 4#64} := by
  simp [compareSize, capacity, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Ea.addr, Ea.offset, Value.trunc_q,Cpu.setFlags,Cpu.setRip,Cpu.readMem]
  all_goals rfl

theorem capacity_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 121#64) = true)
    (amount : s.regs.get .rax = 2097152) :
    step capacityBranch (step compareSize s) =
      {s with
       flags := Flags.sub .q (capacity s) 2097152 s.flags
       rip := s.rip + if (capacity s).toNat < 2097152 then 121#64 else 6#64} := by
  rw [compare_size s live, capacityBranch, step_jcc _ _ (by exact live)
    (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp only [amount,below,BitVec.add_assoc,show (2097152#64).toNat = 2097152 from rfl]
  split <;> simp_all [Cpu.setRip, BitVec.add_assoc] <;> rfl

theorem status_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 77#64) = true)
    (value : s.regs.get .rax = 0 ∨ s.regs.get .rax = 10) :
    let out := step statusBranch (step testStatus s)
    out.rip = s.rip + (if s.regs.get .rax = 0 then 4#64 else 77#64) ∧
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

theorem point_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 93#64) = true)
    (value : s.regs.get .rax = 0 ∨ s.regs.get .rax = 5) :
    let out := step pointBranch (step testPoint s)
    out.rip = s.rip + (if s.regs.get .rax = 0 then 5#64 else 93#64) ∧
      out.regs = s.regs ∧ out.mem = s.mem ∧ out.ms = none := by
  have tested : step testPoint s =
      (s.undefBit.2.setFlags (Flags.logic .q (Value.trunc .q (s.regs.get .rax)) s.undefBit.1 s.flags)).setRip
        (s.rip + 3#64) := by
    simp [testPoint,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg]
    all_goals rfl
  dsimp only
  rw [tested,pointBranch,step_jcc _ _ (by exact live)
    (fun _ => by simp only [Cpu.setRip,BitVec.add_assoc];exact target)]
  rcases value with ok | bad <;> simp (config := {decide := true})
    [*,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Cpu.setRip,Cpu.setFlags,
     Cpu.undefBit,BitVec.add_assoc]
  all_goals rfl
end Crypto.Kzg.ComputeChallenge.X86_64
