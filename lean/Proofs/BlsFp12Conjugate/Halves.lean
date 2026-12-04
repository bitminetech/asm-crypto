import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.BlsFp6Neg.NestedMemory
import Reference.BlsFp12Conjugate

namespace Crypto.BlsFp12Conjugate

open Crypto.Baseline (Region)

def whole (base : Word) : Region := copiedRegion base 72
def highAddress (base : Word) : Word := base + 288#64
def low (base : Word) : Region := copiedRegion base 36
def high (base : Word) : Region := copiedRegion (highAddress base) 36

theorem high_position {base : Word} (valid : (whole base).Valid) :
    (highAddress base).toNat = base.toNat + 288 := by
  have bound : base.toNat + 576 ≤ 2 ^ 64 := valid
  unfold highAddress
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 288 < 2 ^ 64)]
  exact Nat.mod_eq_of_lt (by omega)

theorem high_valid {base : Word} (valid : (whole base).Valid) : (high base).Valid := by
  change (highAddress base).toNat + 288 ≤ 2 ^ 64
  rw [high_position valid]
  exact valid

theorem low_valid {base : Word} (valid : (whole base).Valid) : (low base).Valid :=
  prefix_valid (by decide : 36 ≤ 72) valid

theorem held_low {base : Word} {p : Word} (inside : (low base).Contains p) : (whole base).Contains p :=
  prefix_subset (by decide : 36 ≤ 72) inside

theorem held_high {base : Word} {p : Word} (valid : (whole base).Valid) (inside : (high base).Contains p) :
    (whole base).Contains p := by
  change (highAddress base).toNat ≤ p.toNat ∧ p.toNat < (highAddress base).toNat + 288 at inside
  rw [high_position valid] at inside
  change base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 576
  omega

theorem low_high_separate {dst src : Word} (valid : (whole src).Valid)
    (shares : dst = src ∨ (whole dst).Disjoint (whole src)) :
    (low dst).Disjoint (high src) := by
  intro p both
  rcases shares with same | apart
  · subst dst
    obtain ⟨⟨_, before⟩, after⟩ := both
    change p.toNat < src.toNat + 288 at before
    change (highAddress src).toNat ≤ p.toNat ∧ _ at after
    rw [high_position valid] at after
    omega
  · exact apart p ⟨held_low both.1, held_high valid both.2⟩

theorem high_shares {dst src : Word} (d : (whole dst).Valid) (r : (whole src).Valid)
    (shares : dst = src ∨ (whole dst).Disjoint (whole src)) :
    highAddress dst = highAddress src ∨ (high dst).Disjoint (high src) := by
  rcases shares with rfl | apart
  · exact Or.inl rfl
  · exact Or.inr fun p both => apart p ⟨held_high d both.1, held_high r both.2⟩

abbrev Fp6 := Crypto.BlsFp6Neg.Coefficients

structure Limbs where
  c0 : Fp6
  c1 : Fp6

def readLimbs (m : Arm64.Memory) (base : Word) : Limbs :=
  ⟨Crypto.BlsFp6Neg.readFp6 m base, Crypto.BlsFp6Neg.readFp6 m (highAddress base)⟩

def Limbs.bytes (a : Limbs) : Element := ⟨a.c0.bytes, a.c1.bytes⟩
def Limbs.values (a : Limbs) : Value := (a.c0.values, a.c1.values)
def Limbs.canonical (a : Limbs) : Prop := a.c0.canonical ∧ a.c1.canonical
def conjugated (a : Limbs) : Limbs := ⟨a.c0, Crypto.BlsFp6Neg.negateCoefficients a.c1⟩

theorem representative_values (c : Fp6) : c.values = representative c.bytes := by
  simp only [representative, Crypto.BlsFp6Neg.Coefficients.values,
    Crypto.BlsFp6Neg.Coefficients.bytes, Crypto.BlsFp2Add.Coefficients.values,
    Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words]

theorem conjugate_values (a0 a1 : Fp6) (valid : a1.canonical) :
    (a0.values, (Crypto.BlsFp6Neg.negateCoefficients a1).values) =
      (representative a0.bytes, Crypto.BlsFp6Neg.reference a1.bytes) :=
  congrArg₂ Prod.mk (representative_values a0) (Crypto.BlsFp6Neg.coefficients_reference a1 valid)

end Crypto.BlsFp12Conjugate
