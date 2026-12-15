import Proofs.BlsSkToPk.RISCVGate

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

theorem mulArgs_bytes : mulArgs =
    [scalar (.addi 10 2 32) 2, scalar (.add 11 0 2) 2, scalar (.addi 12 2 176) 2] := by decide +kernel

theorem mulArgs_effect (s : CPU) :
    let t := execute mulArgs s
    t.reg 10#5 = s.reg 2#5 + 32#64 ∧ t.reg 11#5 = s.reg 2#5 ∧
    t.reg 12#5 = s.reg 2#5 + 176#64 ∧ t.reg 18#5 = s.reg 18#5 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 6#64 := by
  simp (config := {decide := true}) [mulArgs_bytes, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

theorem compressArgs_bytes : compressArgs =
    [scalar (.addi 10 2 176) 2, scalar (.add 11 0 18) 2] := by decide +kernel

theorem compressArgs_effect (s : CPU) :
    let t := execute compressArgs s
    t.reg 10#5 = s.reg 2#5 + 176#64 ∧ t.reg 11#5 = s.reg 18#5 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [compressArgs_bytes, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

theorem success_bytes : success =
    [scalar (.addi 10 0 0) 2] := by decide +kernel

theorem success_effect (s : CPU) :
    let t := execute success s
    t.reg 10#5 = 0#64 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 2#64 := by
  simp (config := {decide := true}) [success_bytes, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

end Crypto.BlsSkToPk.RISCV64
