import Proofs.BlsFp6Neg.ARMCode
import Proofs.BlsFp2Add.ARMEqual
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.BlsFp6Neg

open Crypto.Baseline (Region)
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFp2Add.ARM64 (original_words words_from_read)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

def fullRegion (base : Word) : Region := ⟨base, 288⟩
def laneRegion (base : Word) (lane : Fin 6) : Region := ⟨base + ARM64.offset lane, 48⟩

private theorem lane_start (base : Word) (valid : (fullRegion base).Valid) (lane : Fin 6) :
    (laneRegion base lane).base.toNat = base.toNat + 48 * lane.val := by
  have whole : base.toNat + 288 ≤ 2 ^ 64 := valid
  have bound := lane.isLt
  change (base + BitVec.ofNat 64 (48 * lane.val)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 * lane.val < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + 48 * lane.val < 2 ^ 64)]

theorem lane_valid (base : Word) (valid : (fullRegion base).Valid) (lane : Fin 6) :
    (laneRegion base lane).Valid := by
  have whole : base.toNat + 288 ≤ 2 ^ 64 := valid
  have bound := lane.isLt
  change (laneRegion base lane).base.toNat + 48 ≤ _
  rw [lane_start base valid lane]
  omega

theorem lane_in_full {base p : Word} (valid : (fullRegion base).Valid) (lane : Fin 6)
    (inside : (laneRegion base lane).Contains p) : (fullRegion base).Contains p := by
  have bound := lane.isLt
  change (laneRegion base lane).base.toNat ≤ p.toNat ∧ p.toNat < (laneRegion base lane).base.toNat + 48 at inside
  rw [lane_start base valid lane] at inside
  change base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 288
  omega

theorem lanes_disjoint {dst src : Word} (dstValid : (fullRegion dst).Valid) (srcValid : (fullRegion src).Valid)
    (overlapAllowed : dst = src ∨ (fullRegion dst).Disjoint (fullRegion src)) (a b : Fin 6) (distinct : a ≠ b) :
    (laneRegion dst a).Disjoint (laneRegion src b) := by
  intro p both
  rcases overlapAllowed with rfl | separate
  · have different : a.val ≠ b.val := fun same => distinct (Fin.ext same)
    obtain ⟨left, right⟩ := both
    change (laneRegion dst a).base.toNat ≤ p.toNat ∧ p.toNat < (laneRegion dst a).base.toNat + 48 at left
    change (laneRegion dst b).base.toNat ≤ p.toNat ∧ p.toNat < (laneRegion dst b).base.toNat + 48 at right
    rw [lane_start dst dstValid a] at left
    rw [lane_start dst dstValid b] at right
    omega
  · exact separate p ⟨lane_in_full dstValid a both.1, lane_in_full srcValid b both.2⟩

def writePrefix (m : Arm64.Memory) (base : Word) (word : Fin 6 → Words) : Nat → Arm64.Memory
  | 0 => m
  | count + 1 =>
    if inRange : count < 6 then
      writeWords (writePrefix m base word count) (laneRegion base ⟨count, inRange⟩).base (word ⟨count, inRange⟩)
    else writePrefix m base word count

theorem read_other_lane (m : Arm64.Memory) {dst src : Word} (a b : Fin 6) (word : Words)
    (dstValid : (fullRegion dst).Valid) (srcValid : (fullRegion src).Valid)
    (overlapAllowed : dst = src ∨ (fullRegion dst).Disjoint (fullRegion src)) (distinct : a ≠ b) :
    readWords (writeWords m (laneRegion dst a).base word) (laneRegion src b).base =
      readWords m (laneRegion src b).base := by
  apply original_words
  intro i
  have inSource := caller_region_contains_offset (laneRegion src b) (lane_valid src srcValid b) i.val i.isLt
  exact caller_outside_delta _ (lane_valid dst dstValid a) _ (fun inOutput =>
    lanes_disjoint dstValid srcValid overlapAllowed a b distinct _ ⟨inOutput, inSource⟩)

theorem read_later (m : Arm64.Memory) {dst src : Word} (word : Fin 6 → Words)
    (dstValid : (fullRegion dst).Valid) (srcValid : (fullRegion src).Valid)
    (overlapAllowed : dst = src ∨ (fullRegion dst).Disjoint (fullRegion src)) (current : Fin 6) (count : Nat)
    (later : count ≤ current.val) :
    readWords (writePrefix m dst word count) (laneRegion src current).base =
      readWords m (laneRegion src current).base := by
  induction count with
  | zero => rfl
  | succ n ih =>
    have h : n < 6 := by have := current.isLt; omega
    have apart : (⟨n, h⟩ : Fin 6) ≠ current := by
      intro eq
      have eqCount : n = current.val := congrArg Fin.val eq
      omega
    simp only [writePrefix, dif_pos h]
    exact (read_other_lane _ ⟨n, h⟩ current _ dstValid srcValid overlapAllowed apart).trans (ih (by omega))

theorem prefix_can_read (m : Arm64.Memory) (base : Word) (word : Fin 6 → Words)
    (count : Nat) (p : Word) (bytes : Nat) (permitted : m.canRead p bytes = true) :
    (writePrefix m base word count).canRead p bytes = true := by
  induction count with
  | zero => exact permitted
  | succ n ih =>
    by_cases h : n < 6
    · simp only [writePrefix, dif_pos h]
      exact writeWords_canRead _ _ (nthWord (word ⟨n, h⟩)) 6 _ _ ih
    · simpa only [writePrefix, dif_neg h] using ih

theorem prefix_can_write (m : Arm64.Memory) (base : Word) (word : Fin 6 → Words)
    (count : Nat) (p : Word) (bytes : Nat) (permitted : m.canWrite p bytes = true) :
    (writePrefix m base word count).canWrite p bytes = true := by
  induction count with
  | zero => exact permitted
  | succ n ih =>
    by_cases h : n < 6
    · simp only [writePrefix, dif_pos h]
      exact (writeWords_canWrite _ _ (nthWord (word ⟨n, h⟩)) 6 _ _).trans ih
    · simpa only [writePrefix, dif_neg h] using ih

theorem prefix_frame (m : Arm64.Memory) (base : Word) (word : Fin 6 → Words)
    (valid : (fullRegion base).Valid) (count : Nat) (p : Word) (outside : ¬(fullRegion base).Contains p) :
    (writePrefix m base word count).cells p = m.cells p := by
  induction count with
  | zero => rfl
  | succ n ih =>
    by_cases h : n < 6
    · simp only [writePrefix, dif_pos h]
      have gap := caller_outside_delta (laneRegion base ⟨n, h⟩) (lane_valid base valid ⟨n, h⟩) p
        (fun hit => outside (lane_in_full valid ⟨n, h⟩ hit))
      exact (writeWords_outside _ _ (nthWord (word ⟨n, h⟩)) 6 _ gap).trans ih
    · simpa only [writePrefix, dif_neg h] using ih

theorem read_written (m : Arm64.Memory) (base : Word) (word : Fin 6 → Words)
    (valid : (fullRegion base).Valid) (lane : Fin 6) (count : Nat) (written : lane.val < count) :
    readWords (writePrefix m base word count) (laneRegion base lane).base = word lane := by
  induction count with
  | zero => omega
  | succ n ih =>
    by_cases h : n < 6
    · simp only [writePrefix, dif_pos h]
      by_cases there : n = lane.val
      · have equal : (⟨n, h⟩ : Fin 6) = lane := Fin.ext there
        rw [equal]
        apply words_from_read
        intro i
        exact writeWords_word _ _ (nthWord (word lane)) 6 i.val i.isLt (by decide)
      · have distinct : (⟨n, h⟩ : Fin 6) ≠ lane := fun eq => there (congrArg Fin.val eq)
        exact (read_other_lane _ ⟨n, h⟩ lane _ valid valid (.inl rfl) distinct).trans (ih (by omega))
    · have earlier : lane.val < n := by have := lane.isLt; omega
      simpa only [writePrefix, dif_neg h] using ih earlier

end Crypto.BlsFp6Neg
