import Proofs.KzgFrInverse.RegionSlice

namespace Crypto.BlsFpPow.Standard

open Crypto.Baseline (Region)
open Crypto.Kzg.FrInverse.ARM64 (subregion subregions_disjoint sibling_disjoint)

/-- Slot zero is the accumulator; slot one is the dead table-zero scratch;
slot `n + 1` holds the table entry for a nonzero digit `n`. -/
def slot (frame : Region) (index : Nat) : Region := subregion frame (48 * index) 48

theorem ordered_slots (frame : Region) (valid : frame.Valid) (size : 816 ≤ frame.bytes)
    {i j : Nat} (order : i < j) (bound : j < 17) :
    (slot frame i).Disjoint (slot frame j) := by
  unfold slot
  apply subregions_disjoint valid
  · have := bound; omega
  · omega

theorem accumulator_scratch (frame : Region) (valid : frame.Valid) (size : 816 ≤ frame.bytes) :
    (slot frame 0).Disjoint (slot frame 1) :=
  ordered_slots frame valid size (by decide) (by decide)

theorem digit_scratch (frame : Region) (valid : frame.Valid) (size : 816 ≤ frame.bytes)
    {digit : Nat} (positive : 0 < digit) (bound : digit < 16) :
    (slot frame 1).Disjoint (slot frame (digit + 1)) :=
  ordered_slots frame valid size (by omega) (by omega)

theorem table_build_outputs (frame : Region) (valid : frame.Valid) (size : 816 ≤ frame.bytes)
    {digit : Nat} (lower : 2 ≤ digit) (bound : digit < 16) :
    (slot frame (digit + 1)).Disjoint (slot frame digit) ∧
      (slot frame (digit + 1)).Disjoint (slot frame 2) := by
  constructor <;> apply sibling_disjoint <;> apply ordered_slots frame valid size <;> omega

end Crypto.BlsFpPow.Standard
