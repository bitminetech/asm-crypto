import Proofs.BlsFp6Add.Memory

namespace Crypto.BlsFp6Add

open Crypto.Baseline (Region)
open Crypto.X25519.Add (Word)

def coefficientOffset (i : Fin 3) : Word := BitVec.ofNat 64 (96 * i.val)

def coefficientRegion (base : Word) (i : Fin 3) : Region :=
  ⟨base + coefficientOffset i, 96⟩

private theorem coefficient_start (base : Word) (valid : (fullRegion base).Valid) (i : Fin 3) :
    (coefficientRegion base i).base.toNat = base.toNat + 96 * i.val := by
  have whole : base.toNat + 288 ≤ 2 ^ 64 := valid
  have iBound := i.isLt
  change (base + BitVec.ofNat 64 (96 * i.val)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 96 * i.val < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + 96 * i.val < 2 ^ 64)]

theorem coefficient_valid (base : Word) (valid : (fullRegion base).Valid) (i : Fin 3) :
    (coefficientRegion base i).Valid := by
  have whole : base.toNat + 288 ≤ 2 ^ 64 := valid
  have iBound := i.isLt
  change (coefficientRegion base i).base.toNat + 96 ≤ _
  rw [coefficient_start base valid i]
  omega

theorem coefficient_in_full {base p : Word} (valid : (fullRegion base).Valid) (i : Fin 3)
    (inside : (coefficientRegion base i).Contains p) : (fullRegion base).Contains p := by
  have iBound := i.isLt
  change (coefficientRegion base i).base.toNat ≤ p.toNat ∧
    p.toNat < (coefficientRegion base i).base.toNat + 96 at inside
  rw [coefficient_start base valid i] at inside
  change base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 288
  omega

theorem coefficient_alias {dst src : Word} (dstValid : (fullRegion dst).Valid) (srcValid : (fullRegion src).Valid)
    (overlap : dst = src ∨ (fullRegion dst).Disjoint (fullRegion src)) (i : Fin 3) :
    (coefficientRegion dst i).base = (coefficientRegion src i).base ∨
      (coefficientRegion dst i).Disjoint (coefficientRegion src i) := by
  rcases overlap with rfl | disjoint
  · exact .inl rfl
  · exact .inr (fun p both => disjoint p
      ⟨coefficient_in_full dstValid i both.1, coefficient_in_full srcValid i both.2⟩)

theorem coefficients_disjoint {dst src : Word} (dstValid : (fullRegion dst).Valid)
    (srcValid : (fullRegion src).Valid) (overlap : dst = src ∨ (fullRegion dst).Disjoint (fullRegion src))
    (i j : Fin 3) (distinct : i ≠ j) :
    (coefficientRegion dst i).Disjoint (coefficientRegion src j) := by
  intro p both
  rcases overlap with rfl | disjoint
  · have different : i.val ≠ j.val := fun same => distinct (Fin.ext same)
    obtain ⟨left, right⟩ := both
    change (coefficientRegion dst i).base.toNat ≤ p.toNat ∧
      p.toNat < (coefficientRegion dst i).base.toNat + 96 at left
    change (coefficientRegion dst j).base.toNat ≤ p.toNat ∧
      p.toNat < (coefficientRegion dst j).base.toNat + 96 at right
    rw [coefficient_start dst dstValid i] at left
    rw [coefficient_start dst dstValid j] at right
    omega
  · exact disjoint p ⟨coefficient_in_full dstValid i both.1, coefficient_in_full srcValid j both.2⟩

end Crypto.BlsFp6Add
