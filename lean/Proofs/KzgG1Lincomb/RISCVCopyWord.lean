import Proofs.ARM64.ImportedArithmetic
import Proofs.KzgG1Lincomb.RISCVOperations

namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

set_option maxRecDepth 22000
set_option maxHeartbeats 3500000

set_option linter.unusedSimpArgs false

set_option maxHeartbeats 4800000

def CopyKept (s t : CPU) : Prop :=
  t.reg 2#5 = s.reg 2#5 ∧
  t.reg 8#5 = s.reg 8#5 ∧
  t.reg 9#5 = s.reg 9#5 ∧
  t.reg 18#5 = s.reg 18#5 ∧
  t.reg 19#5 = s.reg 19#5 ∧
  t.reg 20#5 = s.reg 20#5 ∧
  t.reg 21#5 = s.reg 21#5 ∧
  t.reg 22#5 = s.reg 22#5 ∧
  t.reg 23#5 = s.reg 23#5 ∧
  t.reg 25#5 = s.reg 25#5 ∧
  t.reg 26#5 = s.reg 26#5 ∧
  t.reg 27#5 = s.reg 27#5

theorem initWord_effect (s : CPU) :
    let t := execute initWord s
    CopyKept s t ∧
    t.mem = s.mem.write64 (s.reg 9#5 + s.reg 5#5) (s.mem.read64 (s.reg 28#5 + s.reg 5#5)) ∧
    t.reg 9#5 = s.reg 9#5 ∧ t.reg 5#5 = s.reg 5#5 + 8#64 ∧
    t.reg 28#5 = s.reg 28#5 ∧
    t.pc = (if s.reg 5#5 + 8#64 < 144#64 then s.pc else s.pc + 26#64) := by
  simp (config := {decide := true}) [CopyKept,initWord_bytes,initWordOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.write,CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega


theorem clearWord_effect (s : CPU) :
    let t := execute clearWord s
    CopyKept s t ∧
    t.mem = s.mem.write64 (s.reg 29#5 + s.reg 5#5) (s.mem.read64 (s.reg 28#5 + s.reg 5#5)) ∧
    t.reg 29#5 = s.reg 29#5 ∧ t.reg 5#5 = s.reg 5#5 + 8#64 ∧
    t.reg 28#5 = s.reg 28#5 ∧
    t.pc = (if s.reg 5#5 + 8#64 < 144#64 then s.pc else s.pc + 26#64) := by
  simp (config := {decide := true}) [CopyKept,clearWord_bytes,clearWordOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.write,CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega


theorem bucketWord_effect (s : CPU) :
    let t := execute bucketWord s
    CopyKept s t ∧
    t.mem = s.mem.write64 (s.reg 24#5 + s.reg 5#5) (s.mem.read64 (s.reg 21#5 + s.reg 5#5)) ∧
    t.reg 24#5 = s.reg 24#5 ∧ t.reg 5#5 = s.reg 5#5 + 8#64 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.pc = (if s.reg 5#5 + 8#64 < 144#64 then s.pc else s.pc + 26#64) := by
  simp (config := {decide := true}) [CopyKept,bucketWord_bytes,bucketWordOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.write,CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> split <;> simp_all <;> first | rfl | omega


theorem runningWord_eq : runningWord = bucketWord := by rw [runningWord_bytes,bucketWord_bytes];rfl

theorem partialWord_eq : partialWord = bucketWord := by rw [partialWord_bytes,bucketWord_bytes];rfl

theorem totalWord_eq : totalWord = bucketWord := by rw [totalWord_bytes,bucketWord_bytes];rfl

theorem twiceWord_eq : twiceWord = bucketWord := by rw [twiceWord_bytes,bucketWord_bytes];rfl

#print axioms bucketWord_effect
end Crypto.Kzg.G1Lincomb.RISCV64
