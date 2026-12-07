import Proofs.ModularAdd.ARMMemory
import Proofs.P256ModPow.WordBits
import Proofs.ARM64.ImportedCallerEntry
import Proofs.KzgFrFromDigest.Encoding

namespace Crypto.P256.PointLoad

open Crypto.Baseline (Region)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)
open Crypto.P256.ModPow (limbAt exponent_bit)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)

set_option maxRecDepth 12500
set_option maxHeartbeats 5500000

theorem words_value_injective : Function.Injective Words.value := by
  intro a b equal
  have limb (index : Fin 4) : limbAt a index.val = limbAt b index.val := by
    apply BitVec.eq_of_getLsbD_eq
    intro bit bitFit
    let i : Fin 256 := ⟨64 * index.val + bit, by have := index.isLt; omega⟩
    have quotient : i.val / 64 = index.val := by dsimp [i]; omega
    have residue : i.val % 64 = bit := by dsimp [i]; omega
    have main := exponent_bit a i
    have other := exponent_bit b i
    rw [quotient, residue, equal] at main
    rw [quotient, residue] at other
    exact main.trans other.symm
  have low := limb 0
  have midLow := limb 1
  have midHigh := limb 2
  have high := limb 3
  cases a; cases b
  simp_all [limbAt]

theorem read_written_limbs (mem : Arm64.Memory) (address : BitVec 64) (words : Words) :
    readLimbs (writeLimbs mem address words) address = words := by
  have limb (i : Fin 4) := writeWords_word mem address (wordAt words) 4 i.val i.isLt (by decide)
  cases words
  simp [readLimbs, writeLimbs, wordAt] at limb ⊢
  exact ⟨by simpa using limb 0, limb 1, limb 2, limb 3⟩

theorem kept_word (mem : Arm64.Memory) (destination source : Region) (words : Words)
    (dstBytes : destination.bytes = 32) (dst : destination.Valid) (src : source.Valid)
    (separate : destination.Disjoint source) (offset : Nat) (fits : offset + 8 ≤ source.bytes) :
    (writeLimbs mem destination.base words).read64 (source.base + BitVec.ofNat 64 offset) =
      mem.read64 (source.base + BitVec.ofNat 64 offset) := by
  apply read64_eq_of_cells
  intro byte
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have inside : source.Contains (source.base + BitVec.ofNat 64 (offset + byte.val)) :=
    caller_region_contains_offset source src _ (by have := byte.isLt; omega)
  have outside : ¬ destination.Contains (source.base + BitVec.ofNat 64 (offset + byte.val)) :=
    fun overlaps => separate _ ⟨overlaps, inside⟩
  have distance := caller_outside_delta _ dst _ outside
  rw [dstBytes] at distance
  exact writeWords_outside _ _ _ 4 _ distance

theorem kept_limbs (mem : Arm64.Memory) (destination source : Region) (words : Words)
    (dstBytes : destination.bytes = 32) (dst : destination.Valid) (src : source.Valid)
    (separate : destination.Disjoint source) (offset : Nat) (fits : offset + 32 ≤ source.bytes) :
    readLimbs (writeLimbs mem destination.base words) (source.base + BitVec.ofNat 64 offset) =
      readLimbs mem (source.base + BitVec.ofNat 64 offset) := by
  have word (n : Nat) (within : n + 8 ≤ 32) :=
    kept_word mem destination source words dstBytes dst src separate (offset + n) (by omega)
  have first := word 0 (by decide)
  have second := word 8 (by decide)
  have third := word 16 (by decide)
  have fourth := word 24 (by decide)
  simp only [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_zero] at first second third fourth
  simp only [readLimbs, first, second, third, fourth]

theorem read_word_on {left right : Arm64.Memory} {region : Region}
    (valid : region.Valid) (same : ∀ p, region.Contains p → left.cells p = right.cells p)
    (offset : Nat) (fits : offset + 8 ≤ region.bytes) :
    left.read64 (region.base + BitVec.ofNat 64 offset) = right.read64 (region.base + BitVec.ofNat 64 offset) := by
  apply read64_eq_of_cells
  intro slot
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact same _ (caller_region_contains_offset _ valid _ (by have := slot.isLt; omega))

theorem read_limbs_on {left right : Arm64.Memory} {region : Region}
    (valid : region.Valid) (same : ∀ p, region.Contains p → left.cells p = right.cells p)
    (offset : Nat) (fits : offset + 32 ≤ region.bytes) :
    readLimbs left (region.base + BitVec.ofNat 64 offset) = readLimbs right (region.base + BitVec.ofNat 64 offset) := by
  have word (n : Nat) (within : n + 8 ≤ 32) := read_word_on valid same (offset + n) (by omega)
  have first := word 0 (by decide)
  have second := word 8 (by decide)
  have third := word 16 (by decide)
  have fourth := word 24 (by decide)
  simp only [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_zero] at first second third fourth
  simp only [readLimbs, first, second, third, fourth]

theorem read_be_limbs_on {left right : Arm64.Memory} {region : Region}
    (valid : region.Valid) (same : ∀ p, region.Contains p → left.cells p = right.cells p)
    (offset : Nat) (fits : offset + 32 ≤ region.bytes) :
    Crypto.Kzg.FrFromDigest.digestWords left (region.base + BitVec.ofNat 64 offset) =
      Crypto.Kzg.FrFromDigest.digestWords right (region.base + BitVec.ofNat 64 offset) := by
  apply words_value_injective
  simp only [Crypto.Kzg.FrFromDigest.digest_words_value, Crypto.Kzg.FrFromDigest.digestValue,
    Crypto.Kzg.FrFromDigest.digestAt, Vector.toList_mk, List.toList_toArray]
  congr 1
  unfold AES128GHASH.RV64.octets
  apply List.map_congr_left
  intro i position
  have index : i < 32 := List.mem_range.mp position
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold Arm64.Memory.read8
  rw [same _ (caller_region_contains_offset _ valid _ (by omega))]

end Crypto.P256.PointLoad
