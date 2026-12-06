import Proofs.Ed25519ScalarReduce.RISCVProductValue

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 10000
set_option maxHeartbeats 5400000

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.ScalarReduce.ARM64 (modulusLimbs order_words radix_cubed_words)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.P256.ModAdd (Words selectLimbs selectLimbs_value)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.P256.ModMul (radix referenceValue)
open Crypto.P256.ModMul.RISCV64 (leftRegion rightRegion constantRegion)

theorem read_limbs_of_cells {m n : Memory} {p : Addr}
    (same : ∀ i : Fin 32, m.cells (p + BitVec.ofNat 64 i.val) = n.cells (p + BitVec.ofNat 64 i.val)) :
    readLimbs m p = readLimbs n p := by
  apply read_limbs_congr_words
  intro i
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

def stackSlot (cpu : CPU) (off : Nat) : Region := regionSlice (stackRegion cpu) off 32

def lowInput (cpu : CPU) : Words := readLimbs cpu.mem (cpu.reg 10)
def highInput (cpu : CPU) : Words := readLimbs cpu.mem (cpu.reg 10 + 32#64)

attribute [local irreducible] lowerEntry upperEntry sumEntry finalEntry afterLower afterUpper afterSum afterFinal
  ScalarMul.RISCV64.reordered

theorem Invocation.slot_valid {base : Addr} (call : Invocation base) (off : Nat) (fit : off + 32 ≤ 272) :
    (stackSlot call.cpu off).Valid := regionSlice_valid _ _ _ call.stack.valid fit

theorem Invocation.slot_apart {base : Addr} (call : Invocation base)
    (lo hi : Nat) (lower : lo + 32 ≤ hi) (fit : hi + 32 ≤ 272) :
    (stackSlot call.cpu lo).Disjoint (stackSlot call.cpu hi) :=
  regionSlices_disjoint _ _ _ _ _ call.stack.valid lower fit

private theorem Invocation.upper_left {base : Addr} (call : Invocation base) :
    readLimbs (upperEntry call.cpu).mem (stackSlot call.cpu 64).base = highInput call.cpu := by
  obtain ⟨_, low⟩ := call.lower_run
  have g := call.lower_footprint
  have copied : readLimbs (lowerEntry call.cpu).mem (stackSlot call.cpu 64).base = highInput call.cpu := by
    have source := call.snapshot_limbs 4 (by decide)
    have loc : (localRegion call.cpu).base + BitVec.ofNat 64 32 = (stackSlot call.cpu 64).base := by
      change (stackRegion call.cpu).base + 32#64 + 32#64 = (stackRegion call.cpu).base + 64#64
      bv_omega
    change readLimbs (lowerEntry call.cpu).mem ((localRegion call.cpu).base + BitVec.ofNat 64 32) = _ at source
    rw [loc] at source
    exact source
  rw [call.upper_inputs.memory]
  refine (read_limbs_of_cells ?_).trans copied
  intro i
  let p := (stackSlot call.cpu 64).base + BitVec.ofNat 64 i.val
  have inner : (stackSlot call.cpu 64).Contains p :=
    caller_region_contains_offset _ (call.slot_valid 64 (by decide)) i.val i.isLt
  rw [← ScalarMul.RISCV64.reorder_memory (lowerEntry call.cpu)]
  refine product_frame low.arithmetic call.lower_regions p ?_ ?_
  · rw [g.result]
    exact fun h => call.slot_apart 64 96 (by decide) (by decide) p ⟨inner, h⟩
  · rw [g.stack]
    exact fun h => call.slot_apart 0 64 (by decide) (by decide) p ⟨h, inner⟩

private theorem UpperRun.numeric {base : Addr} {call : Invocation base} {answer : Words}
    (body : UpperRun base call.cpu answer) :
    answer.value = referenceValue order (highInput call.cpu).value (radix ^ 3 % order) := by
  let t := ScalarMul.RISCV64.reordered (upperEntry call.cpu)
  have g := call.upper_footprint
  have left : readLimbs t.mem (leftRegion t).base = highInput call.cpu := by
    rw [g.left, ScalarMul.RISCV64.reorder_memory]
    exact call.upper_left
  have right : readLimbs t.mem (rightRegion t).base = modulusLimbs 13 := by
    rw [g.right, ScalarMul.RISCV64.reorder_memory]
    exact pool_words _ _ call.upper_pool_word 13 (by decide)
  have header : (readLimbs t.mem (constantRegion t).base).value = order := by
    rw [g.header, ScalarMul.RISCV64.reorder_memory]
    exact (congrArg Words.value (pool_words _ _ call.upper_pool_word 0 (by decide))).trans order_words
  have value := product_value body.arithmetic call.upper_regions header
  rwa [left, right, radix_cubed_words] at value

structure SumWords (cpu : CPU) (a b : Words) : Prop where
  left : readLimbs (sumEntry cpu).mem (stackSlot cpu 96).base = a
  right : readLimbs (sumEntry cpu).mem (stackSlot cpu 128).base = b
  low : a.value = referenceValue order (lowInput cpu).value (radix ^ 2 % order)
  high : b.value = referenceValue order (highInput cpu).value (radix ^ 3 % order)

theorem Invocation.sum_words {base : Addr} (call : Invocation base) : ∃ a b, SumWords call.cpu a b := by
  obtain ⟨a, low⟩ := call.lower_run
  obtain ⟨b, high⟩ := call.upper_run
  have g := call.upper_footprint
  have left : readLimbs (afterLower call.cpu).mem (stackSlot call.cpu 96).base = a := by
    have stored := product_stored low.arithmetic
    rwa [call.lower_footprint.result] at stored
  have right : readLimbs (afterUpper call.cpu).mem (stackSlot call.cpu 128).base = b := by
    have stored := product_stored high.arithmetic
    rwa [g.result] at stored
  have retained : readLimbs (afterUpper call.cpu).mem (stackSlot call.cpu 96).base =
      readLimbs (afterLower call.cpu).mem (stackSlot call.cpu 96).base := by
    apply read_limbs_of_cells
    intro i
    let p := (stackSlot call.cpu 96).base + BitVec.ofNat 64 i.val
    have inner : (stackSlot call.cpu 96).Contains p :=
      caller_region_contains_offset _ (call.slot_valid 96 (by decide)) i.val i.isLt
    rw [← call.upper_inputs.memory, ← ScalarMul.RISCV64.reorder_memory (upperEntry call.cpu)]
    refine product_frame high.arithmetic call.upper_regions p ?_ ?_
    · rw [g.result]
      exact fun h => call.slot_apart 96 128 (by decide) (by decide) p ⟨inner, h⟩
    · rw [g.stack]
      exact fun h => call.slot_apart 0 96 (by decide) (by decide) p ⟨h, inner⟩
  rw [← call.sum_inputs.memory] at right
  exact ⟨a, b, ⟨(congrArg (fun m => readLimbs m (stackSlot call.cpu 96).base) call.sum_inputs.memory).trans
    (retained.trans left), right, low.numeric call rfl, high.numeric⟩⟩

private theorem Invocation.sum_pool_word {base : Addr} (call : Invocation base) (i : Fin 17) :
    (sumEntry call.cpu).mem.read64 ((poolRegion base).base + BitVec.ofNat 64 (8 * i.val)) =
      BitVec.ofNat 64 modulusWords[i.val]! := by
  obtain ⟨_, high⟩ := call.upper_run
  refine Eq.trans ?_ (call.upper_pool_word i)
  rw [call.sum_inputs.memory]
  apply read64_eq_of_cells
  intro j
  let p := (poolRegion base).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have inPool : (poolRegion base).Contains p := by
    unfold p
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ call.pool.valid _ (by change 8 * i.val + j.val < 136; omega)
  have g := call.upper_footprint
  have outside (off : Nat) (fit : off + 32 ≤ 272) : ¬ (stackSlot call.cpu off).Contains p :=
    fun hit => call.stackPool p ⟨regionSlice_inside _ _ _ call.stack.valid fit p hit, inPool⟩
  rw [← ScalarMul.RISCV64.reorder_memory (upperEntry call.cpu)]
  refine product_frame high.arithmetic call.upper_regions p ?_ ?_
  · rw [g.result]
    exact outside 128 (by decide)
  · rw [g.stack]
    exact outside 0 (by decide)

theorem Invocation.sum_value {base : Addr} (call : Invocation base) :
    ∃ a b, SumWords call.cpu a b ∧
      (afterSum call.cpu).mem = writeLimbs (sumEntry call.cpu).mem (stackSlot call.cpu 32).base
        (selectLimbs a b (modulusLimbs 0)) ∧
      (selectLimbs a b (modulusLimbs 0)).value = (a.value + b.value) % order := by
  obtain ⟨a, b, words⟩ := call.sum_words
  refine ⟨a, b, words, ?_, ?_⟩
  · have args := call.sum_inputs
    have left : (sumEntry call.cpu).reg 11 = (stackSlot call.cpu 96).base := by
      rw [args.left]
      change (stackRegion call.cpu).base + 32#64 + 64#64 = (stackRegion call.cpu).base + 96#64
      bv_omega
    have right : (sumEntry call.cpu).reg 12 = (stackSlot call.cpu 128).base := by
      rw [args.right]
      change (stackRegion call.cpu).base + 32#64 + 96#64 = (stackRegion call.cpu).base + 128#64
      bv_omega
    have table : readLimbs (sumEntry call.cpu).mem ((sumEntry call.cpu).reg 13) = modulusLimbs 0 := by
      rw [args.table]
      have words := pool_words _ _ call.sum_pool_word 0 (by decide)
      change readLimbs (sumEntry call.cpu).mem ((poolRegion base).base + 0#64) = _ at words
      rwa [BitVec.add_zero] at words
    rw [call.sum_run.memory, args.result, left, right, words.left, words.right, table]
    rfl
  · have smallA : a.value < (modulusLimbs 0).value := by
      rw [order_words, words.low]
      exact montgomeryBound _ _
    have smallB : b.value < (modulusLimbs 0).value := by
      rw [order_words, words.high]
      exact montgomeryBound _ _
    rw [selectLimbs_value _ _ _ smallA smallB, order_words]

end Crypto.Ed25519.ScalarReduce.RISCV64
