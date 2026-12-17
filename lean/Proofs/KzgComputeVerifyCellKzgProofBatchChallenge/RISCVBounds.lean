import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVCapacity

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Branch Instruction)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

theorem commitExit_effect (s : CPU) :
    run commitExit s = s.advance (if (s.reg 26).toNat < (s.reg 24).toNat then 4 else 48) := by
  rw [commitExit_bytes]
  simp (config := {decide := true}) [commitExitOps,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Branch.taken,BitVec.ult,CPU.advance]
  split <;> simp_all
  rw [if_neg (by omega)]

theorem indexExit_effect (s : CPU) :
    run indexExit s = s.advance (if (s.reg 6).toNat < (s.reg 25).toNat then 4 else 22) := by
  rw [indexExit_bytes]
  simp (config := {decide := true}) [indexExitOps,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Branch.taken,BitVec.ult,CPU.advance]
  split <;> simp_all
  rw [if_neg (by omega)]

theorem proofExit_effect (s : CPU) :
    run proofExit s = s.advance (if (s.reg 26).toNat < (s.reg 25).toNat then 4 else 30) := by
  rw [proofExit_bytes]
  simp (config := {decide := true}) [proofExitOps,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Branch.taken,BitVec.ult,CPU.advance]
  split <;> simp_all
  rw [if_neg (by omega)]

theorem cellExit_effect (s : CPU) :
    run cellExit s = s.advance (if (s.reg 26).toNat < (s.reg 25).toNat then 4 else 32) := by
  rw [cellExit_bytes]
  simp (config := {decide := true}) [cellExitOps,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Branch.taken,BitVec.ult,CPU.advance]
  split <;> simp_all
  rw [if_neg (by omega)]

theorem indexBad_effect (s : CPU) :
    run indexBad s = s.advance (if (s.reg 7).toNat < (s.reg 24).toNat then 4 else 288) := by
  rw [indexBad_bytes]
  simp (config := {decide := true}) [indexBadOps,run,scalar,Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Branch.taken,BitVec.ult,CPU.advance]
  split <;> simp_all
  rw [if_neg (by omega)]

#print axioms commitExit_effect
#print axioms indexExit_effect
#print axioms proofExit_effect
#print axioms cellExit_effect
#print axioms indexBad_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
