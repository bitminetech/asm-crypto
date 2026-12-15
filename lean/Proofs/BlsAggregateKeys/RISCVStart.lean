import Proofs.BlsAggregateKeys.RISCVCopyReplay
import Proofs.BlsAggregateKeys.RISCVSetup

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsAggregateKeys.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

theorem first_start (s : CPU) :
    let t := execute setX s
    t.reg 29#5 = s.pc + 24164#64 ∧ t.reg 30#5 = s.reg 2#5 + 0#64 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 18#64 ∧
    t.reg 7#5 = 6#64 ∧ t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 + s.reg 9#5 ∧ t.reg 20#5 = s.reg 20#5 := by
  simp (config := {decide := true}) [setX_bytes, startX, firstKey, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

theorem second_start (s : CPU) :
    let t := execute setY s
    t.reg 29#5 = s.pc + 24128#64 ∧ t.reg 30#5 = s.reg 2#5 + 48#64 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 18#64 ∧
    t.reg 7#5 = 6#64 ∧ t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧ t.reg 20#5 = s.reg 20#5 := by
  simp (config := {decide := true}) [setY_bytes, startY, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

theorem clear_start (s : CPU) :
    let t := execute setZ s
    t.reg 30#5 = s.reg 2#5 + 96#64 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 6#64 ∧
    t.reg 7#5 = 6#64 ∧ t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧ t.reg 20#5 = s.reg 20#5 := by
  simp (config := {decide := true}) [setZ_bytes, startZ, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

theorem commitArgs_bytes : commitArgs =
    [scalar (.add 29 0 2) 2,scalar (.add 30 0 18) 2,scalar (.addi 7 0 18) 2] := by decide +kernel

theorem output_bytes : writeOutput = Crypto.BlsG1Mul.Standard.RISCV64.roundCopy := by decide +kernel

theorem output_start (s : CPU) :
    let t := execute commitArgs s
    t.reg 29#5 = s.reg 2#5 ∧ t.reg 30#5 = s.reg 18#5 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 6#64 ∧
    t.reg 7#5 = 18#64 ∧ t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧ t.reg 20#5 = s.reg 20#5 := by
  simp (config := {decide := true}) [commitArgs_bytes, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

end Crypto.BlsAggregateKeys.RISCV64
