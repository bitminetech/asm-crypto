import Proofs.KzgFrInverse.ARMBlockMemory
import Proofs.KzgFrInverse.ARMBody
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64
  (writeWords read64_eq_of_cells writeWords_outside)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs)

abbrev subregion := Crypto.HMACSHA256.regionSlice

theorem subregion_valid {r : Region} {off width : Nat} (valid : r.Valid) (fits : off + width ≤ r.bytes) :
    (subregion r off width).Valid :=
  Crypto.HMACSHA256.regionSlice_valid r off width valid fits

theorem subregion_member {r : Region} {off width : Nat} {p : Word} (valid : r.Valid)
    (fits : off + width ≤ r.bytes) (inside : (subregion r off width).Contains p) : r.Contains p :=
  Crypto.HMACSHA256.regionSlice_inside r off width valid fits p inside

theorem subregions_disjoint {r : Region} {a n b m : Nat} (valid : r.Valid)
    (fits : b + m ≤ r.bytes) (separated : a + n ≤ b) :
    (subregion r a n).Disjoint (subregion r b m) :=
  Crypto.HMACSHA256.regionSlices_disjoint r a n b m valid separated fits

theorem sibling_disjoint {a b : Region} (apart : a.Disjoint b) : b.Disjoint a :=
  fun p h => apart p ⟨h.2, h.1⟩

end Crypto.Kzg.FrInverse.ARM64
