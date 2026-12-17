import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Capacity

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def statusFlags (s : Cpu) :=
  s.undefBit.2.setFlags (Flags.logic .q (s.regs.get .rax) s.undefBit.1 s.flags)

private theorem branch_status (s : Cpu) (bytes : Nat) (delta : Val) (live : s.ms = none)
    (target : canonical (s.rip + 3#64 + BitVec.ofNat 64 bytes + delta) = true) :
    execute [⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩,⟨.jcc .ne delta,bytes⟩] s =
      (statusFlags s).setRip (if s.regs.get .rax = 0 then s.rip + 3#64 + BitVec.ofNat 64 bytes
        else s.rip + 3#64 + BitVec.ofNat 64 bytes + delta) := by
  have test : step ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ s =
      (statusFlags s).setRip (s.rip + 3#64) := by
    simp [statusFlags,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.getReg,Value.trunc_q,Cpu.setFlags,Cpu.setRip]
  simp only [execute,List.foldl_cons,List.foldl_nil]
  rw [test,step_jcc _ _ (by exact live) (fun _ => by simp only [Cpu.setRip];exact target)]
  by_cases zero : s.regs.get .rax = 0 <;>
    simp [statusFlags,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc_q,
      Cpu.setRip,Cpu.setFlags,Cpu.undefBit,zero]

theorem commitBad_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 308#64) = true) :
    execute commitBad s = (statusFlags s).setRip
      (s.rip + if s.regs.get .rax = 0 then 9#64 else 308#64) := by
  rw [commitBad_bytes,commitBadOps,branch_status s _ _ live (by simp only [BitVec.add_assoc];exact target)]
  split <;> simp only [BitVec.add_assoc] <;> rfl

theorem indicesBad_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 193#64) = true) :
    execute indicesBad s = (statusFlags s).setRip
      (s.rip + if s.regs.get .rax = 0 then 9#64 else 193#64) := by
  rw [indicesBad_bytes,indicesBadOps,branch_status s _ _ live (by simp only [BitVec.add_assoc];exact target)]
  split <;> simp only [BitVec.add_assoc] <;> rfl

theorem proofBad_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 242#64) = true) :
    execute proofBad s = (statusFlags s).setRip
      (s.rip + if s.regs.get .rax = 0 then 9#64 else 242#64) := by
  rw [proofBad_bytes,proofBadOps,branch_status s _ _ live (by simp only [BitVec.add_assoc];exact target)]
  split <;> simp only [BitVec.add_assoc] <;> rfl

theorem cellBad_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 80#64) = true) :
    execute cellBad s = (statusFlags s).setRip
      (s.rip + if s.regs.get .rax = 0 then 5#64 else 80#64) := by
  rw [cellBad_bytes,cellBadOps,branch_status s _ _ live (by simp only [BitVec.add_assoc];exact target)]
  split <;> simp only [BitVec.add_assoc] <;> rfl

theorem hashBad_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 24#64) = true) :
    execute hashBad s = (statusFlags s).setRip
      (s.rip + if s.regs.get .rax = 0 then 5#64 else 24#64) := by
  rw [hashBad_bytes,hashBadOps,branch_status s _ _ live (by simp only [BitVec.add_assoc];exact target)]
  split <;> simp only [BitVec.add_assoc] <;> rfl

#print axioms commitBad_effect
#print axioms indicesBad_effect
#print axioms proofBad_effect
#print axioms cellBad_effect
#print axioms hashBad_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
