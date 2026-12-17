import Proofs.ARM64.ImportedArithmetic
import Proofs.KzgG1Lincomb.RISCVOperations

namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

set_option maxRecDepth 22000
set_option maxHeartbeats 4400000

set_option linter.unusedSimpArgs false


private theorem extend_zero (x : BitVec 8) : x.setWidth 64 = 0#64 ↔ x = 0#8 := by
  revert x; decide +kernel

theorem scanDigit_effect (s : CPU) :
    let t := execute scanDigit s
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.mem.read8 ((s.reg 22#5 <<< 5) + (s.reg 20#5 + s.reg 23#5)) ≠ 0#8 then 28#64 else 16#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 ∧
    t.reg 6#5 = (s.mem.read8 ((s.reg 22#5 <<< 5) + (s.reg 20#5 + s.reg 23#5))).zeroExtend 64 := by
  simp (config := {decide := true}) [scanDigit_bytes,scanDigitOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    Crypto.RISCV64.Width.load,CPU.reg,CPU.advance,CPU.put,extend_zero,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  all_goals try split <;> simp_all [extend_zero,BitVec.add_assoc]

theorem bucketDigit_effect (s : CPU) :
    let t := execute bucketDigit s
    t.mem = s.mem ∧
    t.pc = s.pc + (if s.mem.read8 ((s.reg 22#5 <<< 5) + (s.reg 20#5 + s.reg 23#5)) = 0#8 then 68#64 else 16#64) ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 ∧
    t.reg 6#5 = (s.mem.read8 ((s.reg 22#5 <<< 5) + (s.reg 20#5 + s.reg 23#5))).zeroExtend 64 := by
  simp (config := {decide := true}) [bucketDigit_bytes,bucketDigitOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    Crypto.RISCV64.Width.load,CPU.reg,CPU.advance,CPU.put,extend_zero,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  all_goals try split <;> simp_all [extend_zero,BitVec.add_assoc]

#print axioms bucketDigit_effect
end Crypto.Kzg.G1Lincomb.RISCV64
