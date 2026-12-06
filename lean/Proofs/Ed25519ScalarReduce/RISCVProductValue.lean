import Proofs.Ed25519ScalarReduce.RISCVReturn
import Proofs.Ed25519ScalarReduce.Arithmetic

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 10000
set_option maxHeartbeats 4500000

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.Ed25519.ScalarReduce.ARM64 (modulusLimbs order_words radix_squared_words)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open Crypto.P256.ModMul (radix referenceValue referenceBytes)
open Crypto.P256.ModMul.RISCV64 (Footprints SerialResult savedMemory saved_words initialLeft initialRight
  initialModulus load_limbs_outside leftRegion rightRegion constantRegion resultRegion)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE toLE)

theorem read_limbs_congr_words {m n : Memory} {p q : Addr}
    (h : ∀ i : Fin 4, m.read64 (p + BitVec.ofNat 64 (8 * i.val)) =
      n.read64 (q + BitVec.ofNat 64 (8 * i.val))) : readLimbs m p = readLimbs n q := by
  have zero : m.read64 p = n.read64 q := by
    have word := h 0
    change m.read64 (p + 0#64) = n.read64 (q + 0#64) at word
    simpa only [BitVec.add_zero] using word
  have one : m.read64 (p + 8#64) = n.read64 (q + 8#64) := h 1
  have two : m.read64 (p + 16#64) = n.read64 (q + 16#64) := h 2
  have three : m.read64 (p + 24#64) = n.read64 (q + 24#64) := h 3
  simp only [readLimbs, zero, one, two, three]

attribute [local irreducible] lowerEntry upperEntry finalEntry afterLower afterUpper afterSum afterFinal
  ScalarMul.RISCV64.reordered

theorem Invocation.snapshot_limbs {base : Addr} (call : Invocation base)
    (start : Nat) (fits : start + 4 ≤ 8) :
    readLimbs (lowerEntry call.cpu).mem ((localRegion call.cpu).base + BitVec.ofNat 64 (8 * start)) =
    readLimbs call.cpu.mem (sourceAddress call.cpu start) := by
  rw [call.lower_inputs.memory]
  apply read_limbs_congr_words
  intro i
  let j : Fin 8 := ⟨start + i.val, by have := i.isLt; omega⟩
  have shift : BitVec.ofNat 64 (8 * start) + BitVec.ofNat 64 (8 * i.val) =
      BitVec.ofNat 64 (8 * j.val) := by
    change _ = BitVec.ofNat 64 (8 * (start + i.val))
    rw [Nat.mul_add, BitVec.ofNat_add]
  unfold sourceAddress
  rw [BitVec.add_assoc, BitVec.add_assoc, shift]
  exact call.snapshot_word j

theorem product_inputs {s : CPU} (extent : Footprints s) :
    initialModulus s = (readLimbs s.mem (constantRegion s).base).value ∧
    initialLeft s = (readLimbs s.mem (leftRegion s).base).value ∧
    initialRight s = (readLimbs s.mem (rightRegion s).base).value := by
  have table := load_limbs_outside s extent.stack (constantRegion s) extent.constants extent.constantsSeparate
    (by change 32 ≤ 40; decide)
  have left := load_limbs_outside s extent.stack (leftRegion s) extent.left extent.leftSeparate
    (by change 32 ≤ 32; decide)
  have right := load_limbs_outside s extent.stack (rightRegion s) extent.right extent.rightSeparate
    (by change 32 ≤ 32; decide)
  exact ⟨congrArg Words.value table, congrArg Words.value left, congrArg Words.value right⟩

private theorem encoded_nat (number : Nat) (fits : number < radix) : ofLE (toLE 32 number) = number :=
  (ofLE_toLE 32 number).trans (Nat.mod_eq_of_lt fits)

theorem product_value {s after : CPU} {result : Words} (native : SerialResult s after result)
    (extent : Footprints s) (modulus : (readLimbs s.mem (constantRegion s).base).value = order) :
    result.value = referenceValue order (readLimbs s.mem (leftRegion s).base).value
      (readLimbs s.mem (rightRegion s).base).value := by
  let left := readLimbs s.mem (leftRegion s).base
  let right := readLimbs s.mem (rightRegion s).base
  obtain ⟨header, first, second⟩ := product_inputs extent
  have bytes := native.functional
  rw [header.trans modulus, first, second] at bytes
  change toLE 32 result.value = referenceBytes (toLE 32 order) (toLE 32 left.value) (toLE 32 right.value) at bytes
  have small : order < radix := by decide +kernel
  rw [referenceBytes, encoded_nat _ left.value_lt, encoded_nat _ right.value_lt, encoded_nat _ small] at bytes
  have value := congrArg ofLE bytes
  rwa [encoded_nat _ result.value_lt, encoded_nat _ ((montgomeryBound left.value right.value).trans small)] at value

theorem written_limbs (m : Memory) (addr : Addr) (result : Words) :
    readLimbs (writeLimbs m addr result) addr = result := by
  unfold writeLimbs
  let limb := Crypto.P256.ModAdd.RISCV64.wordAt result
  have w0 : (Crypto.HMACSHA256.ARM64.writeWords m addr limb 4).read64 addr = limb 0 := by
    have word := writeWords_word m addr limb 4 0 (by decide) (by decide)
    simpa only [Nat.mul_zero, BitVec.add_zero] using word
  have w1 := writeWords_word m addr limb 4 1 (by decide) (by decide)
  have w2 := writeWords_word m addr limb 4 2 (by decide) (by decide)
  have w3 := writeWords_word m addr limb 4 3 (by decide) (by decide)
  change readLimbs (Crypto.HMACSHA256.ARM64.writeWords m addr limb 4) addr = result
  have one : (Crypto.HMACSHA256.ARM64.writeWords m addr limb 4).read64 (addr + 8#64) = limb 1 := w1
  have two : (Crypto.HMACSHA256.ARM64.writeWords m addr limb 4).read64 (addr + 16#64) = limb 2 := w2
  have three : (Crypto.HMACSHA256.ARM64.writeWords m addr limb 4).read64 (addr + 24#64) = limb 3 := w3
  simp only [readLimbs, w0, one, two, three]
  cases result
  rfl

theorem product_stored {s after : CPU} {result : Words} (native : SerialResult s after result) :
    readLimbs after.mem (resultRegion s).base = result := by
  rw [native.memory]
  exact written_limbs _ _ _

theorem product_frame {s after : CPU} {result : Words} (native : SerialResult s after result)
    (extent : Footprints s) (p : Addr) (away : ¬ (resultRegion s).Contains p)
    (above : ¬ (Crypto.P256.ModMul.RISCV64.stackRegion s).Contains p) : after.mem.cells p = s.mem.cells p := by
  have noOutput := caller_outside_delta _ extent.result p away
  have noStack := caller_outside_delta _ extent.stack p above
  rw [native.memory, writeLimbs]
  refine (writeWords_outside _ _ _ _ _ noOutput).trans ?_
  rw [saved_words]
  exact writeWords_outside _ _ _ _ _ noStack

theorem LowerRun.numeric {base : Addr} {cpu : CPU} {answer : Words}
    (body : LowerRun base cpu answer) (call : Invocation base) (cpuEq : call.cpu = cpu) :
    answer.value = referenceValue order (readLimbs cpu.mem (cpu.reg 10)).value (radix ^ 2 % order) := by
  subst cpu
  let t := ScalarMul.RISCV64.reordered (lowerEntry call.cpu)
  have geometry := call.lower_footprint
  have left : readLimbs t.mem (leftRegion t).base = readLimbs call.cpu.mem (call.cpu.reg 10) := by
    rw [geometry.left, ScalarMul.RISCV64.reorder_memory]
    simpa only [regionSlice, sourceAddress, Nat.mul_zero, BitVec.add_zero] using call.snapshot_limbs 0 (by decide)
  have right : readLimbs t.mem (rightRegion t).base = modulusLimbs 9 := by
    rw [geometry.right, ScalarMul.RISCV64.reorder_memory]
    exact pool_words _ _ call.lower_pool_word 9 (by decide)
  have header : (readLimbs t.mem (constantRegion t).base).value = order := by
    rw [geometry.header, ScalarMul.RISCV64.reorder_memory]
    exact (congrArg Words.value (pool_words _ _ call.lower_pool_word 0 (by decide))).trans order_words
  have value := product_value body.arithmetic call.lower_regions header
  rwa [left, right, radix_squared_words] at value

end Crypto.Ed25519.ScalarReduce.RISCV64
