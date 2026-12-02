import Proofs.HMACSHA256.RegionSlice

namespace Crypto.AES128CTR

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlice_subset disjoint_subsets)

theorem regions_disjoint_swap {a b : Region} (apart : a.Disjoint b) : b.Disjoint a :=
  fun p hit => apart p ⟨hit.2, hit.1⟩

theorem region_byte_outside {read written : Region} (validRead : read.Valid) (validWrite : written.Valid)
    (apart : read.Disjoint written) (i : Nat) (bound : i < read.bytes) :
    written.bytes ≤ (read.base + BitVec.ofNat 64 i - written.base).toNat :=
  caller_outside_delta written validWrite _ (fun hit => apart _ ⟨caller_region_contains_offset read validRead i bound, hit⟩)

theorem region_subrange_outside {a b : Region} (validA : a.Valid) (validB : b.Valid) (apart : a.Disjoint b)
    (i j bytes : Nat) (withinA : i < a.bytes) (withinB : j + bytes ≤ b.bytes) :
    bytes ≤ (a.base + BitVec.ofNat 64 i - (b.base + BitVec.ofNat 64 j)).toNat := by
  exact region_byte_outside validA (regionSlice_valid b j bytes validB withinB)
    (disjoint_subsets apart (fun _ h => h) (regionSlice_inside b j bytes validB withinB)) i withinA

theorem regions_lane_outside {a b : Region} (validA : a.Valid) (validB : b.Valid) (apart : a.Disjoint b)
    (i j k : Fin 8) (fitsA : 64 ≤ a.bytes) (fitsB : 64 ≤ b.bytes) :
    8 ≤ (a.base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 k.val -
      (b.base + BitVec.ofNat 64 (8 * j.val))).toNat := by
  have laneA := i.isLt
  have laneB := j.isLt
  have byte := k.isLt
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact region_subrange_outside validA validB apart (8 * i.val + k.val) (8 * j.val) 8 (by omega) (by omega)

end Crypto.AES128CTR
