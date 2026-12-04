import Proofs.X25519Cswap.Mask
import Proofs.AES128CTR.RegionGeometry
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.X25519Cswap

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.AES128CTR (regions_disjoint_swap region_byte_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_canRead writeWords_canWrite
  writeWords_outside read64_eq_of_cells)

abbrev Addr := BitVec 64
def fieldRegion (base : Addr) : Region := ⟨base, 32⟩
def wordOffset (base : Addr) (i : Nat) : Addr := base + BitVec.ofNat 64 (8 * i)
def memoryWord (mem : Arm64.Memory) (base : Addr) (i : Nat) : BitVec 64 := mem.read64 (wordOffset base i)

structure FieldRegions (a b : Addr) : Prop where
  leftValid : (fieldRegion a).Valid
  rightValid : (fieldRegion b).Valid
  apart : (fieldRegion a).Disjoint (fieldRegion b)

def exchangeSlice (mem : Arm64.Memory) (a b : Addr) (n : Nat) (swap : Bool) : Arm64.Memory :=
  let x := memoryWord mem a
  let y := memoryWord mem b
  writeWords (writeWords mem a (if swap then y else x) n) b (if swap then x else y) n

theorem exchangeSlice_outside (mem : Arm64.Memory) (a b p : Addr) (n : Nat) (swap : Bool)
    (left : 8 * n ≤ (p - a).toNat) (right : 8 * n ≤ (p - b).toNat) :
    (exchangeSlice mem a b n swap).cells p = mem.cells p := by
  unfold exchangeSlice
  rw [writeWords_outside _ _ _ _ _ right, writeWords_outside _ _ _ _ _ left]

def Slice (ptr : Addr) (start count : Nat) : Region := regionSlice (fieldRegion ptr) (8 * start) (8 * count)

private theorem fieldByte (a : Addr) (valid : (fieldRegion a).Valid) (i : Fin 4) (j : Fin 8) :
    (fieldRegion a).Contains (wordOffset a i.val + BitVec.ofNat 64 j.val) := by
  rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by change _ < 32; have := i.isLt; have := j.isLt; omega)

private theorem oppositeByte {a b : Addr} (valid : FieldRegions a b) (i : Fin 4) (j : Fin 8)
    (start count : Nat) (fit : start + count ≤ 4) :
    8 * count ≤ (wordOffset a i.val + BitVec.ofNat 64 j.val - wordOffset b start).toNat := by
  have size : 8 * start + 8 * count ≤ (fieldRegion b).bytes := by change _ ≤ 32; omega
  exact caller_outside_delta (Slice b start count) (regionSlice_valid _ _ _ valid.rightValid size) _
    (fun hit => valid.apart _ ⟨fieldByte a valid.leftValid i j,
      regionSlice_inside _ _ _ valid.rightValid size _ hit⟩)

private theorem sameByte (a : Addr) (valid : (fieldRegion a).Valid) (i : Fin 4) (j : Fin 8)
    (start count : Nat) (fit : start + count ≤ 4) (outside : i.val < start ∨ start + count ≤ i.val) :
    8 * count ≤ (wordOffset a i.val + BitVec.ofNat 64 j.val - wordOffset a start).toNat := by
  have size : 8 * start + 8 * count ≤ (fieldRegion a).bytes := by change _ ≤ 32; omega
  have wordSize : 8 * i.val + 8 ≤ (fieldRegion a).bytes := by change _ ≤ 32; have := i.isLt; omega
  have hit : (Slice a i.val 1).Contains (wordOffset a i.val + BitVec.ofNat 64 j.val) :=
    caller_region_contains_offset _ (regionSlice_valid _ _ _ valid wordSize) j.val j.isLt
  have separated : (Slice a i.val 1).Disjoint (Slice a start count) := by
    rcases outside with before | after
    · exact regionSlices_disjoint _ _ _ _ _ valid (by omega) size
    · exact regions_disjoint_swap (regionSlices_disjoint _ _ _ _ _ valid (by omega) wordSize)
  exact caller_outside_delta (Slice a start count) (regionSlice_valid _ _ _ valid size) _
    (fun h => separated _ ⟨hit, h⟩)

private theorem offset_word (base : Addr) (i start : Nat) (inside : start ≤ i) :
    wordOffset (wordOffset base start) (i - start) = wordOffset base i := by
  unfold wordOffset
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, Nat.add_sub_of_le inside]

theorem exchangeField_left (mem : Arm64.Memory) {a b : Addr} (layout : FieldRegions a b)
    (swap : Bool) (start count : Nat) (fit : start + count ≤ 4) (i : Fin 4) :
    memoryWord (exchangeSlice mem (wordOffset a start) (wordOffset b start) count swap) a i.val =
      if start ≤ i.val ∧ i.val < start + count then
        if swap then memoryWord mem b i.val else memoryWord mem a i.val
      else memoryWord mem a i.val := by
  by_cases inside : start ≤ i.val ∧ i.val < start + count
  · rw [if_pos inside]
    have right (j : Fin 8) := oppositeByte layout i j start count fit
    have first : (exchangeSlice mem (wordOffset a start) (wordOffset b start) count swap).read64 (wordOffset a i.val) =
        (writeWords mem (wordOffset a start)
          (if swap then memoryWord mem (wordOffset b start) else memoryWord mem (wordOffset a start)) count).read64
            (wordOffset a i.val) := by
      apply read64_eq_of_cells
      intro j
      exact writeWords_outside _ _ _ _ _ (right j)
    let values := if swap then memoryWord mem (wordOffset b start) else memoryWord mem (wordOffset a start)
    calc
      _ = (writeWords mem (wordOffset a start) values count).read64 (wordOffset a i.val) := first
      _ = (writeWords mem (wordOffset a start) values count).read64
            (wordOffset (wordOffset a start) (i.val - start)) :=
        congrArg (writeWords mem (wordOffset a start) values count).read64 (offset_word a i.val start inside.1).symm
      _ = values (i.val - start) := writeWords_word _ _ _ count (i.val - start) (by omega) (by omega)
      _ = _ := by cases swap <;> simp [values, memoryWord, offset_word _ _ _ inside.1]
  · rw [if_neg inside]
    have outside : i.val < start ∨ start + count ≤ i.val := by omega
    apply read64_eq_of_cells
    intro j
    exact exchangeSlice_outside _ _ _ _ _ _ (sameByte a layout.leftValid i j start count fit outside)
      (oppositeByte layout i j start count fit)

theorem exchangeField_right (mem : Arm64.Memory) {a b : Addr} (layout : FieldRegions a b)
    (swap : Bool) (start count : Nat) (fit : start + count ≤ 4) (i : Fin 4) :
    memoryWord (exchangeSlice mem (wordOffset a start) (wordOffset b start) count swap) b i.val =
      if start ≤ i.val ∧ i.val < start + count then
        if swap then memoryWord mem a i.val else memoryWord mem b i.val
      else memoryWord mem b i.val := by
  by_cases inside : start ≤ i.val ∧ i.val < start + count
  · rw [if_pos inside]
    let values := if swap then memoryWord mem (wordOffset a start) else memoryWord mem (wordOffset b start)
    let m := writeWords mem (wordOffset a start)
      (if swap then memoryWord mem (wordOffset b start) else memoryWord mem (wordOffset a start)) count
    calc
      _ = (writeWords m (wordOffset b start) values count).read64
            (wordOffset (wordOffset b start) (i.val - start)) :=
        congrArg (writeWords m (wordOffset b start) values count).read64 (offset_word b i.val start inside.1).symm
      _ = values (i.val - start) := writeWords_word _ _ _ count (i.val - start) (by omega) (by omega)
      _ = _ := by cases swap <;> simp [values, memoryWord, offset_word _ _ _ inside.1]
  · rw [if_neg inside]
    have outside : i.val < start ∨ start + count ≤ i.val := by omega
    apply read64_eq_of_cells
    intro j
    have flipped : FieldRegions b a := ⟨layout.rightValid, layout.leftValid, regions_disjoint_swap layout.apart⟩
    exact exchangeSlice_outside _ _ _ _ _ _ (oppositeByte flipped i j start count fit)
      (sameByte b layout.rightValid i j start count fit outside)

theorem exchangeField_frame (mem : Arm64.Memory) {a b : Addr} (layout : FieldRegions a b)
    (swap : Bool) (start count : Nat) (fit : start + count ≤ 4) (p : Addr)
    (offA : ¬(fieldRegion a).Contains p) (offB : ¬(fieldRegion b).Contains p) :
    (exchangeSlice mem (wordOffset a start) (wordOffset b start) count swap).cells p = mem.cells p := by
  have room : 8 * start + 8 * count ≤ 32 := by omega
  apply exchangeSlice_outside
  · apply caller_outside_delta (Slice a start count) (regionSlice_valid _ _ _ layout.leftValid room)
    exact fun hit => offA (regionSlice_inside _ _ _ layout.leftValid room _ hit)
  · apply caller_outside_delta (Slice b start count) (regionSlice_valid _ _ _ layout.rightValid room)
    exact fun hit => offB (regionSlice_inside _ _ _ layout.rightValid room _ hit)

end Crypto.X25519Cswap
