import Proofs.BlsAggregateKeys.RISCVGate

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

theorem validateArgs_bytes : validateArgs =
    [scalar (.add 10 0 19) 2, scalar (.addi 11 2 144) 2] := by decide +kernel

theorem validateArgs_effect (s : CPU) :
    let t := execute validateArgs s
    t.reg 10#5 = s.reg 19#5 ∧
    t.reg 11#5 = s.reg 2#5 + 144#64 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [validateArgs_bytes, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

theorem addArgs_bytes : addArgs =
    [scalar (.add 10 0 2) 2, scalar (.addi 11 2 144) 2, scalar (.addi 12 2 240) 2] := by decide +kernel

theorem addArgs_effect (s : CPU) :
    let t := execute addArgs s
    t.reg 10#5 = s.reg 2#5 ∧
    t.reg 11#5 = s.reg 2#5 + 144#64 ∧
    t.reg 12#5 = s.reg 2#5 + 240#64 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 6#64 := by
  simp (config := {decide := true}) [addArgs_bytes, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

end Crypto.BlsAggregateKeys.RISCV64
