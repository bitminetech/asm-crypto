import Proofs.HMACSHA256.RegionSlice

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

def valuesArea (base : Address) (n : Nat) : Region := ⟨base, 32 * n⟩

def valueArea (base : Address) (n i : Nat) : Region :=
  regionSlice (valuesArea base n) (32 * i) 32

theorem count_fits {base : Address} {n : Nat} (valid : (valuesArea base n).Valid) : n < 2 ^ 64 := by
  change base.toNat + 32 * n ≤ 2 ^ 64 at valid
  omega

theorem value_valid {base : Address} {n i : Nat} (valid : (valuesArea base n).Valid) (index : i < n) :
    (valueArea base n i).Valid :=
  regionSlice_valid (valuesArea base n) _ _ valid (by change 32 * i + 32 ≤ 32 * n; omega)

theorem value_inside {base : Address} {n i : Nat} (valid : (valuesArea base n).Valid) (index : i < n)
    (p : Address) (inside : (valueArea base n i).Contains p) : (valuesArea base n).Contains p :=
  regionSlice_inside (valuesArea base n) _ _ valid (by change 32 * i + 32 ≤ 32 * n; omega) p inside

theorem values_separate {base : Address} {n i j : Nat} (valid : (valuesArea base n).Valid)
    (ordered : i < j) (index : j < n) : (valueArea base n i).Disjoint (valueArea base n j) :=
  regionSlices_disjoint (valuesArea base n) _ _ _ _ valid (by omega) (by change 32 * j + 32 ≤ 32 * n; omega)

theorem value_aligned (base : Address) (n i : Nat) (aligned : base.toNat % 8 = 0) :
    (valueArea base n i).base.toNat % 8 = 0 := by
  change (base + BitVec.ofNat 64 (32 * i)).toNat % 8 = 0
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  rw [Nat.add_mod, aligned]
  omega

end Crypto.Kzg.BlobToPoly
