import Proofs.Ed25519PointDecode.RISCV64SignFinish
import Proofs.Ed25519PointDecode.RISCV64Output

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.Poly1305.RISCV64 (execute)

def resultArea (s : CPU) : Region := ⟨s.reg 8#5, 128⟩

def resultWords (s : CPU) : Fin 12 → Addr :=
  ![s.mem.read64 (s.reg 2#5 + 96#64),
    s.mem.read64 (s.reg 2#5 + 104#64),
    s.mem.read64 (s.reg 2#5 + 112#64),
    s.mem.read64 (s.reg 2#5 + 120#64),
    s.mem.read64 (s.reg 2#5 + 0#64),
    s.mem.read64 (s.reg 2#5 + 8#64),
    s.mem.read64 (s.reg 2#5 + 16#64),
    s.mem.read64 (s.reg 2#5 + 24#64),
    1#64,
    0#64,
    0#64,
    0#64]

def coordinateStores (s : CPU) : List (Nat × Addr) :=
  List.ofFn (fun i : Fin 12 => (i.val * 8, resultWords s i))

attribute [local irreducible] Arm64.Memory.write64 Arm64.Memory.read64 outputCoordinates in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem outputMemory {s : CPU} (stack : (⟨s.reg 2#5, 352⟩ : Region).Valid)
    (output : (resultArea s).Valid)
    (disjoint : (⟨s.reg 2#5, 352⟩ : Region).Disjoint (resultArea s)) :
    (execute outputCoordinates s).mem = storeWords s.mem (s.reg 8#5) (coordinateStores s) := by
  have separate (a : Addr × Addr) (left : a ∈ outputPairs) (b : Addr × Addr) (right : b ∈ outputPairs)
      (i : Fin 8) : 8 ≤ (s.reg 2#5 + b.1 + BitVec.ofNat 64 i.val - (s.reg 8#5 + a.2)).toNat := by
    have outFit : a.2.toNat + 8 ≤ 128 := by
      simp only [outputPairs, List.mem_cons, List.not_mem_nil, or_false] at left
      rcases left with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have stackFit : b.1.toNat + i.val < 352 := by
      have h : b.1.toNat + 8 ≤ 352 := by
        simp only [outputPairs, List.mem_cons, List.not_mem_nil, or_false] at right
        rcases right with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) h
    have atStack := caller_region_contains_offset (⟨s.reg 2#5, 352⟩ : Region)
      stack (b.1.toNat + i.val) stackFit
    have bitAddr (x : Addr) : BitVec.ofNat 64 x.toNat = x := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt x.isLt]
    rw [BitVec.ofNat_add, bitAddr b.1] at atStack
    let word := slice (resultArea s) a.2.toNat 8
    have away : ¬word.Contains (s.reg 2#5 + b.1 + BitVec.ofNat 64 i.val) := by
      intro hit
      apply disjoint _
      refine ⟨?_, slice_inside output outFit (by decide) _ hit⟩
      simpa only [BitVec.add_assoc] using atStack
    have delta := caller_outside_delta word (slice_valid output outFit (by decide)) _ away
    simpa only [word, slice, resultArea, bitAddr a.2] using delta
  have memory := (outputCoordinates_effect s).2.2.2.2
  rw [copyCoordinates_from_source s.mem s.mem _ _ _ (fun _ _ => rfl) separate] at memory
  have expanded : coordinateStores s = [(0, s.mem.read64 (s.reg 2#5 + 96#64)),
    (8, s.mem.read64 (s.reg 2#5 + 104#64)),
    (16, s.mem.read64 (s.reg 2#5 + 112#64)),
    (24, s.mem.read64 (s.reg 2#5 + 120#64)),
    (32, s.mem.read64 (s.reg 2#5 + 0#64)),
    (40, s.mem.read64 (s.reg 2#5 + 8#64)),
    (48, s.mem.read64 (s.reg 2#5 + 16#64)),
    (56, s.mem.read64 (s.reg 2#5 + 24#64)),
    (64, 1#64),
    (72, 0#64),
    (80, 0#64),
    (88, 0#64)] := rfl
  rw [expanded]
  exact memory

theorem outputWordValue {s : CPU} (stack : (⟨s.reg 2#5, 352⟩ : Region).Valid)
    (output : (resultArea s).Valid)
    (disjoint : (⟨s.reg 2#5, 352⟩ : Region).Disjoint (resultArea s)) (i : Fin 12) :
    (execute outputCoordinates s).mem.read64 (s.reg 8#5 + BitVec.ofNat 64 (i.val * 8)) = resultWords s i := by
  rw [outputMemory stack output disjoint]
  have geometry : ∀ a b : Fin 12, a = b ∨ ∀ digit : Fin 8, 8 ≤
    (BitVec.ofNat 64 (a.val * 8) + BitVec.ofNat 64 digit.val - BitVec.ofNat 64 (b.val * 8)).toNat := by decide +kernel
  apply readStoredWord
  · exact List.mem_ofFn.mpr ⟨i, rfl⟩
  · intro entry present
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp present
    rcases geometry i j with rfl | apart
    · exact .inl rfl
    · exact .inr apart

attribute [local irreducible] Arm64.Memory.write64 Arm64.Memory.read64 outputCoordinates in
set_option maxRecDepth 16000 in
theorem outputValues {s : CPU} (stack : (⟨s.reg 2#5, 352⟩ : Region).Valid)
    (output : (resultArea s).Valid)
    (disjoint : (⟨s.reg 2#5, 352⟩ : Region).Disjoint (resultArea s)) :
    let t := execute outputCoordinates s
    fieldAt t (s.reg 8#5) = fieldAt s (localField s 96).base ∧
    fieldAt t (s.reg 8#5 + 32#64) = fieldAt s (localField s 0).base ∧
    fieldAt t (s.reg 8#5 + 64#64) = PointDecode.one := by
  let t := execute outputCoordinates s
  let p := s.reg 8#5
  have h := outputWordValue stack output disjoint
  have w0 : t.mem.read64 (p + 0#64) = s.mem.read64 (s.reg 2#5 + 96#64) := h 0
  have w1 : t.mem.read64 (p + 8) = s.mem.read64 (s.reg 2#5 + 104#64) := h 1
  have w2 : t.mem.read64 (p + 16) = s.mem.read64 (s.reg 2#5 + 112#64) := h 2
  have w3 : t.mem.read64 (p + 24) = s.mem.read64 (s.reg 2#5 + 120#64) := h 3
  have w4 : t.mem.read64 (p + 32#64) = s.mem.read64 (s.reg 2#5 + 0#64) := h 4
  have w5 : t.mem.read64 (p + 40#64) = s.mem.read64 (s.reg 2#5 + 8#64) := h 5
  have w6 : t.mem.read64 (p + 48#64) = s.mem.read64 (s.reg 2#5 + 16#64) := h 6
  have w7 : t.mem.read64 (p + 56#64) = s.mem.read64 (s.reg 2#5 + 24#64) := h 7
  have w8 : t.mem.read64 (p + 64#64) = 1#64 := h 8
  have w9 : t.mem.read64 (p + 72#64) = 0#64 := h 9
  have w10 : t.mem.read64 (p + 80#64) = 0#64 := h 10
  have w11 : t.mem.read64 (p + 88#64) = 0#64 := h 11
  dsimp only
  change fieldAt t p = _ ∧ fieldAt t (p + 32#64) = _ ∧ fieldAt t (p + 64#64) = _
  have low : t.mem.read64 p = s.mem.read64 (s.reg 2#5 + 96#64) := by simpa only [BitVec.add_zero] using w0
  constructor
  · unfold fieldAt memoryWords
    simp only [localField, Crypto.X25519.Add.fieldRegion, BitVec.add_assoc, BitVec.reduceAdd]
    rw [low, w1, w2, w3]
  constructor
  · unfold fieldAt memoryWords
    simp only [localField, Crypto.X25519.Add.fieldRegion, BitVec.add_assoc, BitVec.reduceAdd, BitVec.add_zero] at w4 ⊢
    rw [w4, w5, w6, w7]
    rfl
  · unfold fieldAt memoryWords
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    rw [w8, w9, w10, w11]
    decide +kernel


open Crypto.ARM64.Imported (write64_cells_outside)

theorem outputMemoryKeeps {s : CPU} (stack : (⟨s.reg 2#5, 352⟩ : Region).Valid)
    (output : (resultArea s).Valid)
    (disjoint : (⟨s.reg 2#5, 352⟩ : Region).Disjoint (resultArea s))
    (p : Addr) (outside : ¬(resultArea s).Contains p) :
    (execute outputCoordinates s).mem.cells p = s.mem.cells p := by
  have within : ∀ pair ∈ coordinateStores s, pair.1 + 8 ≤ 128 := by
    intro pair seen
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp seen
    have := i.isLt
    simp only
    omega
  have off (k : Nat) (fit : k + 8 ≤ 128) :
      8 ≤ (p - (s.reg 8#5 + BitVec.ofNat 64 k)).toNat :=
    caller_outside_delta (slice (resultArea s) k 8) (slice_valid output fit (by decide)) p
      (fun hit => outside (slice_inside output fit (by decide) p hit))
  rw [outputMemory stack output disjoint]
  generalize coordinateStores s = stores at within ⊢
  generalize s.mem = m
  induction stores generalizing m with
  | nil => rfl
  | cons word rest ih =>
    change (storeWords (m.write64 (s.reg 8#5 + BitVec.ofNat 64 word.1) word.2) (s.reg 8#5) rest).cells p = _
    rw [ih (fun pair h => within pair (List.mem_cons_of_mem _ h)) _]
    exact write64_cells_outside _ _ _ _ (off _ (within word List.mem_cons_self))

end Crypto.Ed25519.PointDecode.RISCV64
