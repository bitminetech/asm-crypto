import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.BlsFpNeg.ARM64Serial

set_option autoImplicit false

namespace Crypto.BlsG1Double

open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (Word)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copiedRegion prefix_subset prefix_valid)

def selectWord (m : Arm64.Memory) (original computed : Word) (zero : Bool) (i : Nat) : Word :=
  m.read64 ((if zero then original else computed) + BitVec.ofNat 64 (8*i))

def selectMemory (m : Arm64.Memory) (dst original computed : Word) (zero : Bool) (n : Nat) : Arm64.Memory :=
  writeWords m dst (selectWord m original computed zero) n

/-- A later word survives earlier stores even when the source is the output. -/
theorem later_read (m : Arm64.Memory) (dst src : Word) (values : Nat → Word) (n i count : Nat)
    (dv : (copiedRegion dst count).Valid) (sv : (copiedRegion src count).Valid)
    (aliases : dst = src ∨ (copiedRegion dst count).Disjoint (copiedRegion src count))
    (later : n ≤ i) (fit : i < count) :
    (writeWords m dst values n).read64 (src + BitVec.ofNat 64 (8*i)) =
      m.read64 (src + BitVec.ofNat 64 (8*i)) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have jFit := j.isLt
  let p := src + BitVec.ofNat 64 (8*i+j.val)
  have inSource : (copiedRegion src count).Contains p := by
    exact caller_region_contains_offset _ sv _ (by change 8*i+j.val < 8*count; omega)
  have outside : ¬(copiedRegion dst n).Contains p := by
    rcases aliases with same | disjoint
    · subst dst
      intro before
      have volume : src.toNat + 8*count ≤ 2^64 := sv
      have value : p.toNat = src.toNat + (8*i+j.val) := by
        rw [show p = src + BitVec.ofNat 64 (8*i+j.val) from rfl, BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      change _ ∧ p.toNat < src.toNat + 8*n at before
      omega
    · exact fun inside => disjoint p ⟨prefix_subset (by omega : n ≤ count) inside, inSource⟩
  exact writeWords_outside _ _ _ _ p (caller_outside_delta _ (prefix_valid (by omega : n ≤ count) dv) p outside)

theorem selected_coordinate (m : Arm64.Memory) (dst original computed : Word) (zero : Bool)
    (i : Fin 3) :
    readWords (selectMemory m dst original computed zero 18) (dst + BitVec.ofNat 64 (48*i.val)) =
      readWords m ((if zero then original else computed) + BitVec.ofNat 64 (48*i.val)) := by
  generalize h : selectMemory m dst original computed zero 18 = out
  have word (j : Fin 6) :
      out.read64
        (dst + BitVec.ofNat 64 (48*i.val) + BitVec.ofNat 64 (8*j.val)) =
      m.read64 ((if zero then original else computed) + BitVec.ofNat 64 (48*i.val) + BitVec.ofNat 64 (8*j.val)) := by
    have offset : 48*i.val+8*j.val = 8*(6*i.val+j.val) := by omega
    rw [← h]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, offset, selectMemory]
    have bound : 6*i.val+j.val < 18 := by have := i.isLt; have := j.isLt; omega
    exact writeWords_word _ _ _ _ _ bound (by decide)
  have zeroOffset := word 0
  simp only [Fin.val_zero, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at zeroOffset
  simp only [readWords, Crypto.BlsFpNeg.Words.mk.injEq]
  exact ⟨zeroOffset, word 1, word 2, word 3, word 4, word 5⟩

end Crypto.BlsG1Double
