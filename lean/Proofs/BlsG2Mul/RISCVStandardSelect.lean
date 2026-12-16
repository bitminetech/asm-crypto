import Proofs.BlsG2Mul.RISCVStandardBit

namespace Crypto.BlsG2Mul.Standard.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute)

set_option maxRecDepth 19000
set_option maxHeartbeats 11000000

def selectSetup : List Op := span 48 3

theorem setup_exact :
    selectSetup = [scalar (.addi 28 2 288) 4, scalar (.add 29 0 20) 2,
      scalar (.addi 30 0 36) 4] := by decide +kernel

theorem select_exact :
    selectRound = [scalar (.load .double 6 28 0) 4,
      scalar (.load .double 7 29 0) 4, scalar (.xor 7 7 6) 4,
      scalar (.and 7 7 5) 4, scalar (.xor 6 6 7) 4,
      scalar (.store .double 6 28 0) 4, scalar (.addi 28 28 8) 2,
      scalar (.addi 29 29 8) 2, scalar (.addi 30 30 (-1#64)) 2,
      scalar (.branch .ne 30 0 (-30#64)) 4] := by decide +kernel

theorem setup_effect (s : CPU) :
    let t := execute selectSetup s
    t.reg 28#5 = s.reg 2#5 + 288#64 ∧ t.reg 29#5 = s.reg 20#5 ∧
      t.reg 30#5 = 36#64 ∧ t.reg 5#5 = s.reg 5#5 ∧
      t.reg 2#5 = s.reg 2#5 ∧ t.mem = s.mem ∧ t.pc = s.pc + 10#64 := by
  simp (config := {decide := true}) [setup_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg, BitVec.add_assoc]

#print axioms setup_exact
#print axioms select_exact
#print axioms setup_effect
end Crypto.BlsG2Mul.Standard.RISCV64
