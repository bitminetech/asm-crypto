import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVOperations
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Capacity
import Proofs.KzgFrInverse.RISCVEntry

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Instruction Branch reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
def guardRun (s : CPU) := FrInverse.RISCV64.run ((enter.drop 24) ++ capacity) s

theorem capacity_pc (s : CPU) (m n : Nat)
    (cm : 24 + 48 * m < 2^64) (cn : 24 + 8 * n < 2^64)
    (counts : s.reg 7 = BitVec.ofNat 64 m + BitVec.ofNat 64 n) :
    (guardRun s).pc = s.pc +
      if (s.mem.read64 (s.reg 22)).toNat < 2097152 + 8192 * (m+n) then 368#64 else 18#64 := by
  simp only [← blocks_exact m n (s.mem.read64 (s.reg 22)) cm cn, ← counts]
  rw [guardRun,enter_bytes,capacity_bytes]
  simp (config := {decide := true}) [enterOps,capacityOps,FrInverse.RISCV64.run,Op.step,scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Branch.taken, BitVec.ult,reg_advance,reg_put,pc_advance,Crypto.RISCV64.pc_put,
    BitVec.add_assoc,show s.reg 0#5 = 0#64 from reg_zero s, Crypto.RISCV64.Width.load]
  all_goals split <;> simp [CPU.advance,CPU.put,BitVec.add_assoc]

#print axioms capacity_pc
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
