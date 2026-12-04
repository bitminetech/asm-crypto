import Reference.BlsG2Neg
import Proofs.BlsFp2Neg.ARMSerial

namespace Crypto.BlsG2Neg

open Crypto.Baseline
open Crypto.BlsFp2Neg.ARM64 (readCoefficients)

def pointRegion (base : Address) : Region := ⟨base, 288⟩
def coordinate (base : Address) (i : Fin 3) : Address := base + BitVec.ofNat 64 (96 * i.val)
def coordinateRegion (base : Address) (i : Fin 3) : Region := ⟨coordinate base i, 96⟩

theorem coordinate_address {base : Address} (valid : (pointRegion base).Valid) (i : Fin 3) :
    (coordinate base i).toNat = base.toNat + 96 * i.val := by
  have inside := i.isLt
  change base.toNat + 288 ≤ 2 ^ 64 at valid
  unfold coordinate
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 96 * i.val < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + 96 * i.val < 2 ^ 64)]

theorem coordinate_valid {base : Address} (valid : (pointRegion base).Valid) (i : Fin 3) :
    (coordinateRegion base i).Valid := by
  have inside := i.isLt
  change base.toNat + 288 ≤ 2 ^ 64 at valid
  change (coordinate base i).toNat + 96 ≤ 2 ^ 64
  rw [coordinate_address valid]
  omega

theorem coordinate_inside {base p : Address} (valid : (pointRegion base).Valid) (i : Fin 3)
    (h : (coordinateRegion base i).Contains p) : (pointRegion base).Contains p := by
  have inside := i.isLt
  change base.toNat + 288 ≤ 2 ^ 64 at valid
  change (coordinate base i).toNat ≤ p.toNat ∧ p.toNat < (coordinate base i).toNat + 96 at h
  rw [coordinate_address valid] at h
  change base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 288
  omega

theorem coordinate_disjoint {src dst : Address}
    (srcValid : (pointRegion src).Valid) (dstValid : (pointRegion dst).Valid)
    (sameOrDisjoint : src = dst ∨ (pointRegion src).Disjoint (pointRegion dst))
    {i j : Fin 3} (different : i ≠ j) :
    (coordinateRegion src i).Disjoint (coordinateRegion dst j) := by
  intro p both
  rcases sameOrDisjoint with rfl | separate
  · have iBound := i.isLt
    have jBound := j.isLt
    have unequal : i.val ≠ j.val := fun h => different (Fin.ext h)
    change ((coordinate src i).toNat ≤ p.toNat ∧ p.toNat < (coordinate src i).toNat + 96) ∧
      ((coordinate src j).toNat ≤ p.toNat ∧ p.toNat < (coordinate src j).toNat + 96) at both
    rw [coordinate_address srcValid, coordinate_address srcValid] at both
    omega
  · exact separate p ⟨coordinate_inside srcValid i both.1, coordinate_inside dstValid j both.2⟩

theorem coordinate_alias {src dst : Address}
    (srcValid : (pointRegion src).Valid) (dstValid : (pointRegion dst).Valid)
    (sameOrDisjoint : src = dst ∨ (pointRegion src).Disjoint (pointRegion dst)) (i : Fin 3) :
    coordinate src i = coordinate dst i ∨ (coordinateRegion src i).Disjoint (coordinateRegion dst i) := by
  rcases sameOrDisjoint with rfl | separate
  · exact Or.inl rfl
  · exact Or.inr fun p both =>
      separate p ⟨coordinate_inside srcValid i both.1, coordinate_inside dstValid i both.2⟩

def pointAt (m : Arm64.Memory) (base : Address) : Point :=
  ⟨(readCoefficients m (coordinate base 0)).bytes,
    (readCoefficients m (coordinate base 1)).bytes,
    (readCoefficients m (coordinate base 2)).bytes⟩

end Crypto.BlsG2Neg
