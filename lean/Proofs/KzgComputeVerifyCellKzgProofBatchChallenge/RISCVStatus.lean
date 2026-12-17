import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVCapacity

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Branch Instruction reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

private theorem branch_status (s : CPU) (bytes : Nat) (delta : BitVec 64) :
    run [scalar (.branch .ne 10 0 delta) bytes] s =
      s.advance (if s.reg 10 = 0 then bytes else delta.toNat) := by
  simp [run,scalar,Op.step,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Branch.taken,CPU.advance,
    show s.reg 0#5 = 0 from reg_zero s]
  split <;> simp_all

theorem commitBad_effect (s : CPU) :
    run commitBad s = s.advance (if s.reg 10 = 0 then 4 else 280) := by
  rw [commitBad_bytes]
  exact branch_status s 4 280

theorem indicesBad_effect (s : CPU) :
    run indicesBad s = s.advance (if s.reg 10 = 0 then 2 else 144) := by
  rw [indicesBad_bytes]
  exact branch_status s 2 144

theorem proofBad_effect (s : CPU) :
    run proofBad s = s.advance (if s.reg 10 = 0 then 4 else 276) := by
  rw [proofBad_bytes]
  exact branch_status s 4 276

theorem cellBad_effect (s : CPU) :
    run cellBad s = s.advance (if s.reg 10 = 0 then 2 else 82) := by
  rw [cellBad_bytes]
  exact branch_status s 2 82

theorem hashBad_effect (s : CPU) :
    run hashBad s = s.advance (if s.reg 10 = 0 then 2 else 14) := by
  rw [hashBad_bytes]
  exact branch_status s 2 14

#print axioms commitBad_effect
#print axioms indicesBad_effect
#print axioms proofBad_effect
#print axioms cellBad_effect
#print axioms hashBad_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
