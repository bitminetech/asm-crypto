import Proofs.BlsSkToPk.RISCVSetup

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

theorem generator_start (s : CPU) :
    let t := execute generatorSetup s
    t.reg 29#5 = s.pc + 25606#64 ∧ t.reg 30#5 = s.reg 2#5 + 32#64 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 16#64 ∧
    t.reg 7#5 = 12#64 ∧ t.reg 18#5 = s.reg 18#5 := by
  simp (config := {decide := true}) [generator_setup_bytes, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

theorem one_start (s : CPU) :
    let t := execute oneSetup s
    t.reg 29#5 = s.pc + 25140#64 ∧ t.reg 30#5 = s.reg 2#5 + 128#64 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 18#64 ∧
    t.reg 7#5 = 6#64 ∧ t.reg 18#5 = s.reg 18#5 := by
  simp (config := {decide := true}) [one_setup_bytes, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

end Crypto.BlsSkToPk.RISCV64
