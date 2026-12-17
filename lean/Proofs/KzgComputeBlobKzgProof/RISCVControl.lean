import Proofs.KzgComputeBlobKzgProof.RISCVWrapper
set_option autoImplicit false
namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Instruction Branch reg_advance reg_put pc_advance reg_zero)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op scalar)

theorem capacity_effect (s : CPU) (amount : s.reg 5#5 = 2097152) :
    capacityBranch.step s = s.advance (if (s.reg 6#5).toNat < 2097152 then 136 else 4) := by
  simp [capacityBranch, scalar,Op.step,Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step, Branch.taken, CPU.advance, BitVec.ult,amount]
  split <;> rfl

theorem status_effect (s : CPU) :
    statusBranch.step s = s.advance (if s.reg 10#5 = 0 then 2 else 62) := by
  simp [statusBranch, scalar,Op.step,Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Branch.taken, CPU.advance, reg_zero, beq_eq_decide]
  rw [show s.reg 0#5 = 0 from reg_zero s]
  split <;> simp_all

theorem invalid_effect (s : CPU) :
    invalidBranch.step s = s.advance (if s.reg 10#5 = 0 then 2 else 142) := by
  simp [invalidBranch, scalar,Op.step,Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Branch.taken, CPU.advance, reg_zero, beq_eq_decide]
  rw [show s.reg 0#5 = 0 from reg_zero s]
  split <;> simp_all

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
