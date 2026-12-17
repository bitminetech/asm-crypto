import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Operations
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Capacity
import Proofs.ChaCha20.X86XorControl
import Proofs.KzgFft.X86Control

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
def guardRun (s : Cpu) := execute ((enter.drop 18) ++ capacity) s

theorem capacity_pc (s : Cpu) (m n : Nat)
    (cm : 24 + 48 * m < 2^64) (cn : 24 + 8 * n < 2^64)
    (counts : s.regs.get .rax = BitVec.ofNat 64 m + BitVec.ofNat 64 n)
    (live : s.ms = none) (target : canonical (s.rip + 453#64) = true) :
    (guardRun s).rip = s.rip +
      if (s.mem.readSize .q (s.regs.get .r15)).toNat < 2097152 + 8192 * (m+n) then 453#64 else 22#64 := by
  simp only [← blocks_exact m n (s.mem.readSize .q (s.regs.get .r15)) cm cn, ← counts]
  rw [guardRun,enter_bytes,capacity_bytes]
  have full (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes
  simp only [enterOps,capacityOps,List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append,
    execute,List.foldl_cons,List.foldl_nil]
  rw [step_jcc _ _ (by simp (config := {decide := true}) [step,Cpu.stopped,live,
      Cpu.setFlags,Cpu.setRip,Cpu.setReg,Cpu.writeOperand,Flags.shiftCount])
    (fun _ => by simpa (config := {decide := true}) [step,Cpu.stopped,live,Op.lockIllegal,
      Cpu.setFlags,Cpu.setRip,Cpu.setReg,Cpu.writeOperand,wellFormed2,Operand.isMem,Flags.shiftCount,
      BitVec.add_assoc] using target)]
  simp (config := {decide := true}) [step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.getReg,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
    Flags.shiftCount,Value.writeView,full,
    Regs.get_set_same,Regs.get_set_ne,BitVec.add_assoc,Flags.addResult,Ea.addr,Ea.offset,
    fromReg,Cpu.readMem,Value.uval,Value.trunc,Size.mask]
  all_goals split <;> rfl

#print axioms capacity_pc
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
