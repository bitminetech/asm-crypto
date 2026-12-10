import Proofs.BlsG1Mul.RISCVStandardFinalEntry

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem final_entry_saved (s : CPU) :
    (finalEntry s).reg 9#5 = s.reg 9#5 ∧
    (finalEntry s).reg 18#5 = s.reg 18#5 ∧
    (finalEntry s).reg 19#5 = s.reg 19#5 ∧
    (finalEntry s).reg 20#5 = s.reg 20#5 ∧
    (finalEntry s).reg 21#5 = s.reg 21#5 := by
  simp (config := {decide := true}) [finalEntry, calls_exact.2.2, linkedCall, final_exact,
    execute, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg]

#print axioms final_entry_saved
end Crypto.BlsG1Mul.Standard.RISCV64
