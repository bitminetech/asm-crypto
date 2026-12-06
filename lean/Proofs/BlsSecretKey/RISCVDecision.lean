import Proofs.BlsSecretKey.Arithmetic
import Proofs.BlsSecretKey.RISCVInput
import Proofs.KzgFrFromBytes.RISCVCompare

namespace Crypto.BlsSecretKey.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.Poly1305.RISCV64 (Op execute execute_append)
open Crypto.P256.ModAdd (Words subWord subLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord)
open Crypto.Kzg.FrFromBytes.RISCV64 (compareWord word_compare compare_keeps modulusWordsAt)
open Crypto.Kzg.FrSub (modulusWords)

structure Combined (s out : CPU) : Prop where
  indicator : out.reg 30#5 = flagWord (decide (anyWord (inputValues s) ≠ 0#64))
  memory : out.mem = s.mem
  pc : out.pc = s.pc + 16#64

set_option maxRecDepth 13000 in
theorem combine_effect (s : CPU) : Combined s (execute combine s) := by
  constructor <;> simp (config := {decide := true}) [combine, execute, Op.step,
    Crypto.X25519.Add.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, anyWord, inputValues, flagWord,
    BitVec.add_assoc, Nat.pos_iff_ne_zero]
  simp only [← BitVec.toNat_or]
  have zero (word : BitVec 64) : word.toNat = 0 ↔ word = 0#64 :=
    ⟨fun eq => BitVec.eq_of_toNat_eq eq, fun eq => by rw [eq]; rfl⟩
  simp only [zero, BitVec.or_eq_zero_iff, and_assoc]
  by_cases h12 : s.regs[12] = 0#64 <;> by_cases h13 : s.regs[13] = 0#64 <;>
    by_cases h14 : s.regs[14] = 0#64 <;> by_cases h15 : s.regs[15] = 0#64 <;> simp_all

structure Located (s out : CPU) : Prop where
  address : out.reg 29#5 = s.pc + 0x6578#64
  borrow : out.reg 5#5 = flagWord false
  memory : out.mem = s.mem
  pc : out.pc = s.pc + 10#64

theorem locate_effect (s : CPU) : Located s (execute locate s) := by
  constructor <;> simp (config := {decide := true}) [locate, execute, Op.step,
    Crypto.X25519.Add.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, flagWord, BitVec.add_assoc]

structure Compared (s out : CPU) : Prop where
  borrow : out.reg 5#5 = flagWord (subLimbs (inputValues s) (modulusWordsAt s)).2
  memory : out.mem = s.mem
  pc : out.pc = s.pc + 80#64
  indicator : out.reg 30#5 = s.reg 30#5

set_option maxRecDepth 14000 in
set_option maxHeartbeats 7000000 in
theorem compare_effect (s : CPU) (zero : s.reg 5#5 = flagWord false) :
    Compared s (execute compare s) := by
  let a := execute (compareWord 12 0) s
  let b := execute (compareWord 13 8) a
  let c := execute (compareWord 14 16) b
  let d := execute (compareWord 15 24) c
  let first := (subWord (s.reg 12#5) (s.mem.read64 (s.reg 29#5)) false).2
  let second := (subWord (s.reg 13#5) (s.mem.read64 (s.reg 29#5 + 8#64)) first).2
  let third := (subWord (s.reg 14#5) (s.mem.read64 (s.reg 29#5 + 16#64)) second).2
  have keq (i r : Reg) (off : Nat) (state : CPU)
      (safe : (compareWord i off).all (fun op => !(op.target == some r)) = true) :=
    compare_keeps state i r off safe
  have hA := word_compare s 12 0 false zero (by decide +kernel)
  have fir : a.reg 5#5 = flagWord first := by simpa [a, first] using hA.borrowResult
  have hB := word_compare a 13 8 first fir (by decide +kernel)
  have memB : b.mem = s.mem := hB.memory.trans hA.memory
  have locA : a.reg 29#5 = s.reg 29#5 := keq 12 29 0 s (by decide +kernel)
  have locB : b.reg 29#5 = s.reg 29#5 := (keq 13 29 8 a (by decide +kernel)).trans locA
  have memA : a.mem = s.mem := hA.memory
  have lhsB : a.reg 13#5 = s.reg 13#5 := keq 12 13 0 s (by decide +kernel)
  have sec : b.reg 5#5 = flagWord second := by
    simpa [second, memA, locA, lhsB] using hB.borrowResult
  have hC := word_compare b 14 16 second sec (by decide +kernel)
  have memC : c.mem = s.mem := hC.memory.trans memB
  have locC : c.reg 29#5 = s.reg 29#5 := (keq 14 29 16 b (by decide +kernel)).trans locB
  have lhsC : b.reg 14#5 = s.reg 14#5 :=
    (keq 13 14 8 a (by decide +kernel)).trans (keq 12 14 0 s (by decide +kernel))
  have thi : c.reg 5#5 = flagWord third := by simpa [third, memB, locB, lhsC] using hC.borrowResult
  have hD := word_compare c 15 24 third thi (by decide +kernel)
  have lhsD : c.reg 15#5 = s.reg 15#5 :=
    (keq 14 15 16 b (by decide +kernel)).trans ((keq 13 15 8 a (by decide +kernel)).trans
      (keq 12 15 0 s (by decide +kernel)))
  rw [compare, execute_append, execute_append, execute_append]
  change Compared s d
  refine ⟨?_, hD.memory.trans memC, ?_, ?_⟩
  · simpa [inputValues, modulusWordsAt, subLimbs, first, second, third, memC, locC, lhsD] using hD.borrowResult
  · rw [hD.pc, show c.pc = b.pc + 20#64 from hC.pc, show b.pc = a.pc + 20#64 from hB.pc,
      show a.pc = s.pc + 20#64 from hA.pc]
    simp only [BitVec.add_assoc]
    rfl
  · exact (keq 15 30 24 c (by decide +kernel)).trans ((keq 14 30 16 b (by decide +kernel)).trans
      ((keq 13 30 8 a (by decide +kernel)).trans (keq 12 30 0 s (by decide +kernel))))

end Crypto.BlsSecretKey.RISCV64
