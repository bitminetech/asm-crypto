import Proofs.ARM64.ImportedArithmetic
import Proofs.KzgG1Lincomb.RISCVOperations

namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)

set_option maxRecDepth 22000
set_option maxHeartbeats 4400000

set_option linter.unusedSimpArgs false

theorem initStart_effect (s : CPU) :
    let t := execute initStart s
    t.mem = s.mem ∧
    t.pc = s.pc + 12#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 11#5 ∧
    t.reg 28#5 = s.pc + 5702#64 ∧
    t.reg 5#5 = 0#64 := by
  simp (config := {decide := true}) [initStart_bytes,initStartOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    show s.reg 0#5 = 0#64 from rfl,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> try simp only [BitVec.add_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq,and_self]
  all_goals first | rfl | exact BitVec.mul_comm .. | exact And.intro (BitVec.mul_comm ..) (BitVec.mul_comm ..)

theorem clearStart_effect (s : CPU) :
    let t := execute clearStart s
    t.mem = s.mem ∧
    t.pc = s.pc + 10#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = 1#64 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 24#5 ∧
    t.reg 25#5 = s.reg 25#5 ∧
    t.reg 28#5 = s.pc + 5596#64 := by
  simp (config := {decide := true}) [clearStart_bytes,clearStartOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    show s.reg 0#5 = 0#64 from rfl,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> try simp only [BitVec.add_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq,and_self]
  all_goals first | rfl | exact BitVec.mul_comm .. | exact And.intro (BitVec.mul_comm ..) (BitVec.mul_comm ..)

theorem clearArgs_effect (s : CPU) :
    let t := execute clearArgs s
    t.mem = s.mem ∧
    t.pc = s.pc + 12#64 ∧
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
    t.reg 28#5 = s.reg 28#5 ∧
    t.reg 29#5 = s.reg 22#5 * 144#64 + s.reg 21#5 ∧
    t.reg 5#5 = 0#64 := by
  simp (config := {decide := true}) [clearArgs_bytes,clearArgsOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    show s.reg 0#5 = 0#64 from rfl,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> try simp only [BitVec.add_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq,and_self]
  all_goals first | rfl | exact BitVec.mul_comm .. | exact And.intro (BitVec.mul_comm ..) (BitVec.mul_comm ..)

theorem convertArgs_effect (s : CPU) :
    let t := execute convertArgs s
    t.mem = s.mem ∧
    t.pc = s.pc + 12#64 ∧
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
    t.reg 10#5 = s.reg 25#5 + (s.reg 22#5 <<< 5) ∧
    t.reg 11#5 = s.reg 20#5 + (s.reg 22#5 <<< 5) := by
  simp (config := {decide := true}) [convertArgs_bytes,convertArgsOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    show s.reg 0#5 = 0#64 from rfl,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> try simp only [BitVec.add_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq,and_self]
  all_goals first | rfl | exact BitVec.mul_comm .. | exact And.intro (BitVec.mul_comm ..) (BitVec.mul_comm ..)

theorem bucketArgs_effect (s : CPU) :
    let t := execute bucketArgs s
    t.mem = s.mem ∧
    t.pc = s.pc + 20#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 6#5 * 144#64 + s.reg 21#5 ∧
    t.reg 25#5 = s.reg 25#5 ∧
    t.reg 10#5 = s.reg 6#5 * 144#64 + s.reg 21#5 ∧
    t.reg 11#5 = s.reg 22#5 * 144#64 + s.reg 18#5 ∧
    t.reg 12#5 = s.reg 21#5 := by
  simp (config := {decide := true}) [bucketArgs_bytes,bucketArgsOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    show s.reg 0#5 = 0#64 from rfl,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> try simp only [BitVec.add_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq,and_self]
  all_goals first | rfl | exact BitVec.mul_comm .. | exact And.intro (BitVec.mul_comm ..) (BitVec.mul_comm ..)

theorem runningArgs_effect (s : CPU) :
    let t := execute runningArgs s
    t.mem = s.mem ∧
    t.pc = s.pc + 16#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 25#5 ∧
    t.reg 25#5 = s.reg 25#5 ∧
    t.reg 10#5 = s.reg 25#5 ∧
    t.reg 11#5 = s.reg 22#5 * 144#64 + s.reg 21#5 ∧
    t.reg 12#5 = s.reg 21#5 := by
  simp (config := {decide := true}) [runningArgs_bytes,runningArgsOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    show s.reg 0#5 = 0#64 from rfl,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> try simp only [BitVec.add_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq,and_self]
  all_goals first | rfl | exact BitVec.mul_comm .. | exact And.intro (BitVec.mul_comm ..) (BitVec.mul_comm ..)

theorem partialArgs_effect (s : CPU) :
    let t := execute partialArgs s
    t.mem = s.mem ∧
    t.pc = s.pc + 10#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 25#5 + 144#64 ∧
    t.reg 25#5 = s.reg 25#5 ∧
    t.reg 10#5 = s.reg 25#5 + 144#64 ∧
    t.reg 11#5 = s.reg 25#5 ∧
    t.reg 12#5 = s.reg 21#5 := by
  simp (config := {decide := true}) [partialArgs_bytes,partialArgsOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    show s.reg 0#5 = 0#64 from rfl,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> try simp only [BitVec.add_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq,and_self]
  all_goals first | rfl | exact BitVec.mul_comm .. | exact And.intro (BitVec.mul_comm ..) (BitVec.mul_comm ..)

theorem totalArgs_effect (s : CPU) :
    let t := execute totalArgs s
    t.mem = s.mem ∧
    t.pc = s.pc + 10#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 9#5 ∧
    t.reg 25#5 = s.reg 25#5 ∧
    t.reg 10#5 = s.reg 9#5 ∧
    t.reg 11#5 = s.reg 25#5 + 144#64 ∧
    t.reg 12#5 = s.reg 21#5 := by
  simp (config := {decide := true}) [totalArgs_bytes,totalArgsOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    show s.reg 0#5 = 0#64 from rfl,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> try simp only [BitVec.add_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq,and_self]
  all_goals first | rfl | exact BitVec.mul_comm .. | exact And.intro (BitVec.mul_comm ..) (BitVec.mul_comm ..)

theorem twiceArgs_effect (s : CPU) :
    let t := execute twiceArgs s
    t.mem = s.mem ∧
    t.pc = s.pc + 8#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧
    t.reg 9#5 = s.reg 9#5 ∧
    t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧
    t.reg 20#5 = s.reg 20#5 ∧
    t.reg 21#5 = s.reg 21#5 ∧
    t.reg 22#5 = s.reg 22#5 ∧
    t.reg 23#5 = s.reg 23#5 ∧
    t.reg 24#5 = s.reg 9#5 ∧
    t.reg 25#5 = s.reg 25#5 ∧
    t.reg 10#5 = s.reg 9#5 ∧
    t.reg 11#5 = s.reg 9#5 ∧
    t.reg 12#5 = s.reg 21#5 := by
  simp (config := {decide := true}) [twiceArgs_bytes,twiceArgsOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    show s.reg 0#5 = 0#64 from rfl,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> try simp only [BitVec.add_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq,and_self]
  all_goals first | rfl | exact BitVec.mul_comm .. | exact And.intro (BitVec.mul_comm ..) (BitVec.mul_comm ..)

theorem bucketCopy_effect (s : CPU) :
    let t := execute bucketCopy s
    t.mem = s.mem ∧
    t.pc = s.pc + 2#64 ∧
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
    t.reg 5#5 = 0#64 := by
  simp (config := {decide := true}) [bucketCopy_bytes,bucketCopyOps,execute,Op.step,scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    show s.reg 0#5 = 0#64 from rfl,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_zero,Crypto.RISCV64.pc_put,Crypto.RISCV64.pc_advance,Crypto.RISCV64.reg_advance,BitVec.add_assoc,BitVec.ult_eq_decide,BitVec.lt_def]
  <;> try simp only [BitVec.add_comm,BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.setWidth_eq,and_self]
  all_goals first | rfl | exact BitVec.mul_comm .. | exact And.intro (BitVec.mul_comm ..) (BitVec.mul_comm ..)

theorem runningCopy_eq : runningCopy = bucketCopy := by rw [runningCopy_bytes,bucketCopy_bytes];rfl
theorem partialCopy_eq : partialCopy = bucketCopy := by rw [partialCopy_bytes,bucketCopy_bytes];rfl
theorem totalCopy_eq : totalCopy = bucketCopy := by rw [totalCopy_bytes,bucketCopy_bytes];rfl
theorem twiceCopy_eq : twiceCopy = bucketCopy := by rw [twiceCopy_bytes,bucketCopy_bytes];rfl
#print axioms bucketArgs_effect
end Crypto.Kzg.G1Lincomb.RISCV64
