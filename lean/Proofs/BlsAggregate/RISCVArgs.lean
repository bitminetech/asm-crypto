import Proofs.BlsAggregate.RISCVCapture

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsAggregate.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

theorem parseArgs_bytes : parseArgs =
    [scalar (.add 10 0 19) 2, scalar (.addi 11 2 288) 2] := by decide +kernel

theorem parseArgs_effect (s : CPU) :
    let t := execute parseArgs s
    t.reg 10#5 = s.reg 19#5 ∧
    t.reg 11#5 = s.reg 2#5 + 288#64 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [parseArgs_bytes, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

theorem addArgs_bytes : addArgs =
    [scalar (.add 10 0 21) 2, scalar (.addi 11 2 288) 2, scalar (.add 12 0 22) 2] := by decide +kernel

theorem addArgs_effect (s : CPU) :
    let t := execute addArgs s
    t.reg 10#5 = s.reg 21#5 ∧
    t.reg 11#5 = s.reg 2#5 + 288#64 ∧
    t.reg 12#5 = s.reg 22#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 6#64 := by
  simp (config := {decide := true}) [addArgs_bytes, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

theorem compressArgs_bytes : compressArgs =
    [scalar (.add 10 0 21) 2, scalar (.add 11 0 18) 2] := by decide +kernel

theorem compressArgs_effect (s : CPU) :
    let t := execute compressArgs s
    t.reg 10#5 = s.reg 21#5 ∧
    t.reg 11#5 = s.reg 18#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.mem = s.mem ∧ t.reg 2#5 = s.reg 2#5 ∧ t.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [compressArgs_bytes, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

#print axioms parseArgs_bytes
#print axioms parseArgs_effect
#print axioms addArgs_bytes
#print axioms addArgs_effect
#print axioms compressArgs_bytes
#print axioms compressArgs_effect

end Crypto.BlsAggregate.RISCV64
