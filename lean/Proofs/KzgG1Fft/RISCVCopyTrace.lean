import Proofs.KzgG1Fft.RISCVCalls
import Proofs.KzgG1Fft.RISCVCopyWord
import Proofs.KzgG1Fft.RISCVIndices

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5400000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
variable {s t : Crypto.RISCV64.CPU}

open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

theorem copy_public (pc : s.pc = t.pc)
    (a : s.reg 5#5 = t.reg 5#5) (b : s.reg 24#5 = t.reg 24#5) :
    observations copy s = observations copy t ∧ (observations copy s).length = 5 := by
  simp (config := {decide := true}) [copy_bytes,copyOps,pc,a,b,
    observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,
    Crypto.RISCV64.Width.store,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,CPU.write]


#print axioms copy_public
end Crypto.Kzg.G1Fft.RISCV64
