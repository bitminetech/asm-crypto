import Proofs.Ed25519ScalarReduce.RISCVFinalGeometry

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.P256.ModMul.RISCV64 (saved_words)

def workRegion (s : CPU) : Region := regionSlice (stackRegion s) 0 160

def literalWords : Words := ⟨1, 0, 0, 0⟩

private def oneWord (i : Nat) : Addr := if i = 0 then 1 else 0

theorem one_memory_words (s : CPU) :
    oneMemory s = writeWords s.mem (s.reg 2 + 32#64) oneWord 4 := by
  let p := s.reg 2
  have p8 : p + 32#64 + 8#64 = p + 40#64 := by bv_omega
  have p16 : p + 32#64 + 16#64 = p + 48#64 := by bv_omega
  have p24 : p + 32#64 + 24#64 = p + 56#64 := by bv_omega
  unfold oneMemory
  simp only [writeWords, oneWord, Nat.reduceMul, Nat.reduceEqDiff, if_false, if_true, BitVec.add_zero]
  change _ = ((((s.mem.write64 (p + 32#64) 1).write64 (p + 32#64 + 8#64) 0)
    |>.write64 (p + 32#64 + 16#64) 0).write64 (p + 32#64 + 24#64) 0)
  rw [p8, p16, p24]

private theorem Invocation.avoids_work {base : Addr} (call : Invocation base) (off len : Nat)
    (fit : off + len ≤ 160) (p : Addr) (away : ¬ (workRegion call.cpu).Contains p) :
    ¬ (regionSlice (stackRegion call.cpu) off len).Contains p := by
  have valid : (workRegion call.cpu).Valid := regionSlice_valid _ 0 160 call.stack.valid (by change 160 ≤ 272; decide)
  have same : regionSlice (workRegion call.cpu) off len = regionSlice (stackRegion call.cpu) off len := by
    simp only [workRegion, regionSlice, BitVec.add_zero]
  rw [← same]
  exact fun inside => away (regionSlice_inside _ off len valid fit p inside)

attribute [local irreducible] afterUpper afterSum upperEntry lowerEntry finalEntry

theorem Invocation.final_from_first {base : Addr} (call : Invocation base) (p : Addr)
    (away : ¬ (workRegion call.cpu).Contains p) :
    (finalEntry call.cpu).mem.cells p = (lowerEntry call.cpu).mem.cells p := by
  obtain ⟨_, low⟩ := call.lower_run
  obtain ⟨_, up⟩ := call.upper_run
  have sum := call.sum_run
  have lowerShape := call.lower_footprint
  have upperShape := call.upper_footprint
  let sh := regionSlice (stackRegion call.cpu) 0 32
  let ur := regionSlice (stackRegion call.cpu) 128 32
  let sr := regionSlice (stackRegion call.cpu) 32 32
  let lr := regionSlice (stackRegion call.cpu) 64 32
  have atStack : sh.Valid := regionSlice_valid _ 0 32 call.stack.valid (by change 32 ≤ 272; decide)
  have atUpper : ur.Valid := regionSlice_valid _ 128 32 call.stack.valid (by change 160 ≤ 272; decide)
  have atSum : sr.Valid := regionSlice_valid _ 32 32 call.stack.valid (by change 64 ≤ 272; decide)
  have atLiteral : lr.Valid := regionSlice_valid _ 64 32 call.stack.valid (by change 96 ≤ 272; decide)
  have lowKeep := low.preserves_cell (call := call) p
    (by rw [lowerShape.stack]; exact call.avoids_work 0 32 (by decide) p away)
    (by rw [lowerShape.result]; exact call.avoids_work 96 32 (by decide) p away)
  have literalKeep : (finalEntry call.cpu).mem.cells p = (afterSum call.cpu).mem.cells p := by
    rw [call.final_inputs.memory, one_memory_words]
    have atOne : (afterSum call.cpu).reg 2 + 32#64 = lr.base := by
      rw [sum.stack]
      change (stackRegion call.cpu).base + 32#64 + 32#64 = (stackRegion call.cpu).base + 64#64
      bv_omega
    rw [atOne]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta lr atLiteral p (call.avoids_work 64 32 (by decide) p away))
  have sumKeep : (afterSum call.cpu).mem.cells p = (sumEntry call.cpu).mem.cells p := by
    have atResult : (sumEntry call.cpu).reg 10 = sr.base := call.sum_inputs.result
    rw [sum.memory, writeLimbs, atResult]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta sr atSum p (call.avoids_work 32 32 (by decide) p away))
  have upperKeep : (afterUpper call.cpu).mem.cells p = (upperEntry call.cpu).mem.cells p := by
    have resultGap := caller_outside_delta ur atUpper p (call.avoids_work 128 32 (by decide) p away)
    have stackGap := caller_outside_delta sh atStack p (call.avoids_work 0 32 (by decide) p away)
    have resultLoc : (ScalarMul.RISCV64.reordered (upperEntry call.cpu)).reg 10 = ur.base :=
      congrArg Region.base upperShape.result
    have saveLoc : Crypto.P256.ModMul.RISCV64.savedStack (ScalarMul.RISCV64.reordered (upperEntry call.cpu)) = sh.base :=
      congrArg Region.base upperShape.stack
    rw [up.arithmetic.memory, writeLimbs, resultLoc]
    refine (writeWords_outside _ _ _ _ _ resultGap).trans ?_
    rw [saved_words, saveLoc, ScalarMul.RISCV64.reorder_memory]
    exact writeWords_outside _ _ _ _ _ stackGap
  rw [call.sum_inputs.memory] at sumKeep
  rw [call.upper_inputs.memory] at upperKeep
  exact literalKeep.trans (sumKeep.trans (upperKeep.trans lowKeep))

theorem Invocation.final_parent_unchanged {base : Addr} (call : Invocation base) (p : Addr)
    (away : ¬ (stackRegion call.cpu).Contains p) :
    (finalEntry call.cpu).mem.cells p = call.cpu.mem.cells p := by
  have outside : ¬ (workRegion call.cpu).Contains p :=
    fun h => away (regionSlice_inside _ 0 160 call.stack.valid (by change 160 ≤ 272; decide) p h)
  exact (call.final_from_first p outside).trans (call.lower_unchanged p away)

theorem Invocation.final_pool_word {base : Addr} (call : Invocation base) (i : Fin 17) :
    (finalEntry call.cpu).mem.read64 ((poolRegion base).base + BitVec.ofNat 64 (8 * i.val)) =
      BitVec.ofNat 64 modulusWords[i.val]! := by
  refine Eq.trans ?_ (call.poolWords i)
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have inPool := caller_region_contains_offset _ call.pool.valid (8 * i.val + j) (by
    change 8 * i.val + j.val < 136
    have hi := i.isLt
    have hj := j.isLt
    omega)
  exact call.final_parent_unchanged _ (fun hit => call.stackPool _ ⟨hit, inPool⟩)

theorem Invocation.literal_at_final {base : Addr} (call : Invocation base) :
    readLimbs (finalEntry call.cpu).mem ((localRegion call.cpu).base + 32#64) = literalWords := by
  let p := (localRegion call.cpu).base + 32#64
  have words : (finalEntry call.cpu).mem = writeWords (afterSum call.cpu).mem p oneWord 4 := by
    rw [call.final_inputs.memory, one_memory_words, call.sum_run.stack]
  have lane (i : Fin 4) :
      (finalEntry call.cpu).mem.read64 (p + BitVec.ofNat 64 (8 * i.val)) = oneWord i.val := by
    rw [words, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have w0 := lane 0
  change (finalEntry call.cpu).mem.read64 (p + 0#64) = 1#64 at w0
  rw [BitVec.add_zero] at w0
  have w1 : (finalEntry call.cpu).mem.read64 (p + 8#64) = 0#64 := lane 1
  have w2 : (finalEntry call.cpu).mem.read64 (p + 16#64) = 0#64 := lane 2
  have w3 : (finalEntry call.cpu).mem.read64 (p + 24#64) = 0#64 := lane 3
  change readLimbs (finalEntry call.cpu).mem p = literalWords
  simp only [readLimbs, literalWords, w0, w1, w2, w3]
  rfl

end Crypto.Ed25519.ScalarReduce.RISCV64
