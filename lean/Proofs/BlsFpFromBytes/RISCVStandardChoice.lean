import Proofs.BlsFpFromBytes.RISCVStandardInvocation
import Proofs.BlsFpFromBytes.Arithmetic
import Proofs.BlsFpCanonical.RISCVMemory

namespace Crypto.BlsFpFromBytes.StandardRISCV64

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

open Crypto.BlsFpFromBytes.Standard
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpToBytes (reverseWords)
open Crypto.P256.ModAdd.RISCV64 (flagWord)
open Crypto.BlsFpCanonical.RISCV64 (frameMemory frameBase frame_words)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.BlsFpNeg (modulusWords)

private theorem save_bound (s : CPU) (p : Addr) (past : 160 ≤ (p - frameBase s).toNat) :
    104 ≤ (p - (frameBase s + 48#64)).toNat := by
  rw [← BitVec.sub_sub, BitVec.toNat_sub]
  have width := (p - frameBase s).isLt
  simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  omega

theorem frame_keeps {base : Addr} (c : Invocation base) (p : Addr) (outside : ¬(stackRegion c.cpu).Contains p) :
    (frameMemory c.cpu).cells p = c.cpu.mem.cells p := by
  have away : ¬(localRegion c.cpu).Contains p := fun held => outside (c.local_region.2 p held)
  have offset := caller_outside_delta _ c.local_region.1 p away
  rw [frame_words]
  exact writeWords_outside _ _ _ _ _ (save_bound _ _ offset)

theorem frame_word {base : Addr} (c : Invocation base) (r : Region) (valid : r.Valid)
    (apart : (stackRegion c.cpu).Disjoint r) (off : Nat) (fits : off + 8 ≤ r.bytes) :
    (frameMemory c.cpu).read64 (r.base + BitVec.ofNat 64 off) = c.cpu.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  apply frame_keeps c
  intro member
  apply apart _ ⟨member, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset r valid _ (by have := i.isLt; omega)

theorem frame_limbs {base : Addr} (c : Invocation base) (r : Region) (valid : r.Valid)
    (apart : (stackRegion c.cpu).Disjoint r) (extent : 48 ≤ r.bytes) :
    readLimbs (frameMemory c.cpu) r.base = readLimbs c.cpu.mem r.base := by
  have word (off : Nat) (fits : off + 8 ≤ 48) := frame_word c r valid apart off (fits.trans extent)
  have low := word 0 (by decide)
  simp only [BitVec.add_zero] at low
  unfold readLimbs
  rw [low, word 8 (by decide), word 16 (by decide), word 24 (by decide),
      word 32 (by decide), word 40 (by decide)]

theorem input_preserved {base : Addr} (c : Invocation base) :
    readLimbs (frameMemory c.cpu) (c.cpu.reg 10#5) = readLimbs c.cpu.mem (c.cpu.reg 10#5) :=
  frame_limbs c (inputRegion c.cpu) c.inputValid c.stackInput (Nat.le_refl 48)

attribute [local irreducible] comparedState located

theorem located_modulus {base : Addr} (c : Invocation base) :
    modulusWordsAt (located c.cpu) = modulusWords := by
  have address : (located c.cpu).reg 29 = modulusAt c.cpu.pc := located_pool c.cpu
  have same : modulusWordsAt (located c.cpu) =
      readLimbs (located c.cpu).mem ((located c.cpu).reg 29) := rfl
  rw [same, address, c.pc, ← constants_at, located_memory]
  have apart : (stackRegion c.cpu).Disjoint (parserRegion base) := by
    intro p h
    exact c.scopeSeparated p (Or.inr (Or.inr (Or.inr (Or.inl h.2)))) (Or.inr h.1)
  rw [frame_limbs c _ c.parserValid apart (by change 48 ≤ 48; decide)]
  exact c.parser

theorem compared_pc {base : Addr} (c : Invocation base) : (comparedState c.cpu).pc = base + 604#64 := by
  rw [(compared_effect c.cpu).pc, located_pc]
  rw [c.pc, BitVec.add_assoc]; rfl

theorem compared_borrow {base : Addr} (c : Invocation base) :
    (comparedState c.cpu).reg 5#5 ≠ 0#64 ↔ c.valid := by
  have flag : (comparedState c.cpu).reg 5#5 = _ := (compared_effect c.cpu).borrow
  rw [flag, located_words, located_modulus c, input_preserved c]
  have nonzero (flag : Bool) : flagWord flag ≠ 0#64 ↔ flag = true := by cases flag <;> decide
  rw [nonzero, Crypto.BlsFpFromBytes.compared]
  unfold Invocation.valid
  rw [input_words_value]
  rfl

open Classical in
theorem decision_pc {base : Addr} (c : Invocation base) :
    (decided c.cpu).pc = if c.valid then base + 608#64 else base + 664#64 := by
  rw [decided, test_effect]
  change (comparedState c.cpu).pc +
    (if (comparedState c.cpu).reg 5#5 = 0#64 then 60#64
      else 4#64) = _
  rw [compared_pc c]
  by_cases valid : c.valid
  · rw [if_neg ((compared_borrow c).mpr valid), if_pos valid, BitVec.add_assoc]; rfl
  · rw [if_pos (Classical.not_not.mp (fun nonzero => valid ((compared_borrow c).mp nonzero))),
      if_neg valid, BitVec.add_assoc]
    rfl

theorem decision_memory (s : CPU) : (decided s).mem = frameMemory s := by
  rw [decided, test_effect]
  change (comparedState s).mem = _
  exact (compared_effect s).memory.trans (located_memory s)

theorem decision_reg (s : CPU) (r : Reg) (stable : ¬ scratchReg r) :
    (decided s).reg r = (located s).reg r := by
  rw [decided, test_effect]
  change (comparedState s).reg r = _
  exact (compared_effect s).stable r stable

end Crypto.BlsFpFromBytes.StandardRISCV64
