import Proofs.BlsG1Mul.RISCVStandardCallEntry

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions doubleBase addBase

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem double_entry_saved (s : CPU) :
    (doubleEntry s).reg 9#5 = s.reg 9#5 ∧
    (doubleEntry s).reg 18#5 = s.reg 18#5 ∧
    (doubleEntry s).reg 19#5 = s.reg 19#5 ∧
    (doubleEntry s).reg 20#5 = s.reg 20#5 ∧
    (doubleEntry s).reg 21#5 = s.reg 21#5 := by
  simp (config := {decide := true}) [doubleEntry, calls_exact.1, linkedCall, double_exact,
    execute, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg]

theorem add_entry_saved (s : CPU) :
    (addEntry s).reg 9#5 = s.reg 9#5 ∧
    (addEntry s).reg 18#5 = s.reg 18#5 ∧
    (addEntry s).reg 19#5 = s.reg 19#5 ∧
    (addEntry s).reg 20#5 = s.reg 20#5 ∧
    (addEntry s).reg 21#5 = s.reg 21#5 := by
  simp (config := {decide := true}) [addEntry, calls_exact.2.1, linkedCall, add_exact,
    execute, Op.step, scalar, Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.CPU.reg]

#print axioms double_entry_saved
#print axioms add_entry_saved
end Crypto.BlsG1Mul.Standard.RISCV64
