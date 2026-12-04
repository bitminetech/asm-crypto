import Proofs.KzgFrFromBytes.RISCVInvocation
import Proofs.KzgFrFromDigest.RISCVMemory

namespace Crypto.Kzg.FrFromBytes.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs flagWord)
open Crypto.Kzg.FrFromDigest.RISCV64 (frameMemory frameBase frame_words)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.Kzg.FrSub (modulusWords)

private theorem save_bound (s : CPU) (p : Addr) (past : 144 ≤ (p - frameBase s).toNat) :
    104 ≤ (p - (frameBase s + 32#64)).toNat := by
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

theorem input_preserved {base : Addr} (c : Invocation base) :
    FrFromDigest.digestWords (frameMemory c.cpu) (c.cpu.reg 11#5) =
      FrFromDigest.digestWords c.cpu.mem (c.cpu.reg 11#5) := by
  have addr : (inputRegion c.cpu).base = c.cpu.reg 11#5 := rfl
  have low := frame_word c _ c.inputValid c.stackInput 0 (by change 8 ≤ 32; decide)
  simp only [BitVec.add_zero, addr] at low
  simp only [FrFromDigest.digestWords, ← FrFromDigest.reverse_load_word]
  rw [low, ← addr, frame_word c _ c.inputValid c.stackInput 8 (by change 16 ≤ 32; decide),
    frame_word c _ c.inputValid c.stackInput 16 (by change 24 ≤ 32; decide),
    frame_word c _ c.inputValid c.stackInput 24 (by change 32 ≤ 32; decide)]

attribute [local irreducible] comparedState located

set_option maxRecDepth 15000 in
theorem located_modulus {base : Addr} (c : Invocation base) : modulusWordsAt (located c.cpu) = modulusWords := by
  have mem := located_memory c.cpu
  have low := frame_word c _ c.constantValid c.stackConstants 0 (by change 8 ≤ 40; decide)
  simp only [BitVec.add_zero] at low
  unfold modulusWordsAt
  have address : (located c.cpu).reg 29 = modulusAt c.cpu.pc := located_pool c.cpu
  rw [address, c.pc, ← constants_at, mem, low,
    frame_word c _ c.constantValid c.stackConstants 8 (by change 16 ≤ 40; decide),
    frame_word c _ c.constantValid c.stackConstants 16 (by change 24 ≤ 40; decide),
    frame_word c _ c.constantValid c.stackConstants 24 (by change 32 ≤ 40; decide)]
  exact c.constants

theorem compared_pc {base : Addr} (c : Invocation base) : (comparedState c.cpu).pc = base + 416#64 := by
  rw [(compared_effect c.cpu).pc, located_pc]
  rw [c.pc, BitVec.add_assoc]; rfl

theorem compared_borrow {base : Addr} (c : Invocation base) :
    (comparedState c.cpu).reg 5#5 ≠ 0#64 ↔ c.valid := by
  have flag : (comparedState c.cpu).reg 5#5 = _ := (compared_effect c.cpu).borrowResult
  rw [flag, located_words, located_modulus c, input_preserved c]
  have nonzero (flag : Bool) : flagWord flag ≠ 0#64 ↔ flag = true := by cases flag <;> decide
  rw [nonzero, canonical_test]
  rfl

open Classical in
theorem decision_pc {base : Addr} (c : Invocation base) :
    (decided c.cpu).pc = if c.valid then base + 420#64 else base + 472#64 := by
  rw [decided, test_effect]
  change (comparedState c.cpu).pc +
    (if (comparedState c.cpu).reg 5#5 = 0#64 then BitVec.ofNat 64 (riscvRejectOffset - riscvCompareOffset)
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

theorem decision_reg (s : CPU) (r : Reg) (a : r ≠ 6) (b : r ≠ 7) (c : r ≠ 28) (d : r ≠ 5) :
    (decided s).reg r = (located s).reg r := by
  rw [decided, test_effect]
  change (comparedState s).reg r = _
  exact (compared_effect s).registers r a b c d

end Crypto.Kzg.FrFromBytes.RISCV64
