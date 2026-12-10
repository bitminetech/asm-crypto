import Proofs.BlsG1Mul.RISCVStandardBlocks

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

def doubleSetup := span 29 2

theorem double_exact : doubleSetup =
    [scalar (.add 10 0 2) 2, scalar (.addi 11 2 288) 2] := by decide +kernel

theorem add_exact : addArgs =
    [scalar (.addi 10 2 288) 2, scalar (.addi 11 2 144) 2,
      scalar (.add 12 0 2) 2] := by decide +kernel

theorem final_exact : finalArgs =
    [scalar (.add 10 0 2) 2, scalar (.add 11 0 21) 2,
      scalar (.add 12 0 9) 2] := by decide +kernel

theorem double_effect (s : CPU) :
    let t := execute doubleSetup s
    t.reg 10#5 = s.reg 2#5 ∧ t.reg 11#5 = s.reg 2#5 + 288#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem ∧ t.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [double_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg, BitVec.add_assoc]

theorem add_effect (s : CPU) :
    let t := execute addArgs s
    t.reg 10#5 = s.reg 2#5 + 288#64 ∧ t.reg 11#5 = s.reg 2#5 + 144#64 ∧
    t.reg 12#5 = s.reg 2#5 ∧ t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem ∧ t.pc = s.pc + 6#64 := by
  simp (config := {decide := true}) [add_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg, BitVec.add_assoc]

theorem final_effect (s : CPU) :
    let t := execute finalArgs s
    t.reg 10#5 = s.reg 2#5 ∧ t.reg 11#5 = s.reg 21#5 ∧ t.reg 12#5 = s.reg 9#5 ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem ∧ t.pc = s.pc + 6#64 := by
  simp (config := {decide := true}) [final_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg, BitVec.add_assoc]

#print axioms double_effect
#print axioms add_effect
#print axioms final_effect
end Crypto.BlsG1Mul.Standard.RISCV64
