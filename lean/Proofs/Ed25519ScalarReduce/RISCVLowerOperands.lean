import Proofs.Ed25519ScalarReduce.RISCVLowerMemory
import Proofs.Ed25519ScalarReduce.ARMConstants

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Crypto.ARM64.Imported
open Crypto.Ed25519.ScalarReduce.ARM64 (modulusLimbs)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModMul.RISCV64 (Inputs constantRegion rightRegion initialModulus initialInverse initialRight
  load_limbs_outside read_outside_stack)
open Crypto.RISCV64 (Addr Memory)

theorem pool_words (m : Memory) (start : Addr)
    (data : ∀ i : Fin 17, m.read64 (start + BitVec.ofNat 64 (8 * i.val)) = BitVec.ofNat 64 modulusWords[i.val]!)
    (i : Nat) (fits : i + 4 ≤ 17) :
    readLimbs m (start + BitVec.ofNat 64 (8 * i)) = modulusLimbs i := by
  let p := start + BitVec.ofNat 64 (8 * i)
  have word (j : Nat) (bound : j < 4) :
      m.read64 (p + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 modulusWords[i + j]! := by
    have addr : p + BitVec.ofNat 64 (8 * j) = start + BitVec.ofNat 64 (8 * (i + j)) := by
      rw [Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    rw [addr]
    exact data ⟨i + j, by omega⟩
  have w0 : m.read64 p = BitVec.ofNat 64 modulusWords[i]! := by
    have atZero := word 0 (by decide)
    change m.read64 (p + 0#64) = BitVec.ofNat 64 modulusWords[i + 0]! at atZero
    simpa only [BitVec.add_zero, Nat.add_zero] using atZero
  have w1 : m.read64 (p + 8#64) = BitVec.ofNat 64 modulusWords[i + 1]! := word 1 (by decide)
  have w2 : m.read64 (p + 16#64) = BitVec.ofNat 64 modulusWords[i + 2]! := word 2 (by decide)
  have w3 : m.read64 (p + 24#64) = BitVec.ofNat 64 modulusWords[i + 3]! := word 3 (by decide)
  change readLimbs m p = _
  simp only [readLimbs, modulusLimbs, w0, w1, w2, w3]

attribute [local irreducible] lowerEntry beforeLower copied ScalarMul.RISCV64.reordered

theorem Invocation.lower_child_inputs {base : Addr} (call : Invocation base) :
    Inputs (ScalarMul.RISCV64.reordered (lowerEntry call.cpu)) := by
  let t := ScalarMul.RISCV64.reordered (lowerEntry call.cpu)
  have geometry := call.lower_footprint
  have valid := call.lower_regions
  have table := load_limbs_outside t valid.stack (constantRegion t) valid.constants valid.constantsSeparate
    (by change 32 ≤ 40; decide)
  have right := load_limbs_outside t valid.stack (rightRegion t) valid.right valid.rightSeparate
    (by change 32 ≤ 32; decide)
  have inv := read_outside_stack t valid.stack (constantRegion t) valid.constants valid.constantsSeparate 32
    (by change 40 ≤ 40; decide)
  have atTable : readLimbs t.mem (constantRegion t).base = modulusLimbs 0 := by
    rw [geometry.header, ScalarMul.RISCV64.reorder_memory]
    exact pool_words _ _ call.lower_pool_word 0 (by decide)
  have atRight : readLimbs t.mem (rightRegion t).base = modulusLimbs 9 := by
    rw [geometry.right, ScalarMul.RISCV64.reorder_memory]
    exact pool_words _ _ call.lower_pool_word 9 (by decide)
  have atInv : t.mem.read64 ((constantRegion t).base + BitVec.ofNat 64 32) = BitVec.ofNat 64 modulusWords[4]! := by
    rw [geometry.header, ScalarMul.RISCV64.reorder_memory]
    have word := call.lower_pool_word 4
    change (lowerEntry call.cpu).mem.read64 ((poolRegion base).base + 0#64 + 32#64) = _
    rwa [BitVec.add_zero]
  have tableValue : initialModulus t = order :=
    (congrArg Crypto.P256.ModAdd.Words.value (table.trans atTable)).trans Crypto.Ed25519.ScalarReduce.ARM64.order_words
  have inverse : initialInverse t = negativeInverse := congrArg BitVec.toNat (inv.trans atInv)
  refine ⟨?_, ?_⟩
  · rw [tableValue, inverse]
    exact modulus_valid
  · change (readLimbs (Crypto.P256.ModMul.RISCV64.savedMemory t) (rightRegion t).base).value < initialModulus t
    rw [right, atRight, tableValue]
    decide +kernel

end Crypto.Ed25519.ScalarReduce.RISCV64
