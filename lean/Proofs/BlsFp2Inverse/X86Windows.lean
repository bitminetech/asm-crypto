import Proofs.BlsFp2Inverse.X86Call

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.BlsFp2Square.X86_64 (CanRead CanWrite)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

theorem read_slot {base : Val} (c : Invocation fast base) (slot : Slot) (tracked : slot.tracked) :
    CanRead (slot.area (layout c.cpu)) c.authority := by
  intro p member
  have inside := slot_inside (valid_layout c) slot tracked p member
  cases slot with
  | input => exact c.readInput p inside
  | output => exact c.readOutput p inside
  | temporary => exact c.readStack p (temporary_inside c p inside)

theorem write_destination {base : Val} (c : Invocation fast base) (site : Site) :
    CanWrite (site.destination.area (layout c.cpu)) c.authority := by
  intro p member
  have inside := slot_inside (valid_layout c) site.destination (tracked_destination site) p member
  cases site
  case squareReal => exact c.writeStack p (temporary_inside c p inside)
  case squareImag => exact c.writeStack p (temporary_inside c p inside)
  case invertNorm => exact c.writeStack p (temporary_inside c p inside)
  case imagMagnitude => exact c.writeStack p (temporary_inside c p inside)
  all_goals exact c.writeOutput p inside

theorem nestedFrame_valid {base : Val} (c : Invocation fast base) : (nestedFrame c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 0 + 1008 ≤ 1160; decide)

theorem nestedFrame_inside {base : Val} (c : Invocation fast base) (p : Val) :
    (nestedFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 0 + 1008 ≤ 1160; decide) p

theorem nestedFrame_apart_slot {base : Val} (c : Invocation fast base) (slot : Slot) (tracked : slot.tracked) :
    (nestedFrame c.cpu).Disjoint (slot.area (layout c.cpu)) := by
  intro p ⟨stack, operand⟩
  have cells := slot_inside (valid_layout c) slot tracked p operand
  cases slot with
  | input => exact c.inputStack p ⟨cells, nestedFrame_inside c p stack⟩
  | output => exact c.outputStack p ⟨cells, nestedFrame_inside c p stack⟩
  | temporary =>
    change (temporaryArea (layout c.cpu)).Contains p at cells
    rw [temporary_slice] at cells
    exact regionSlices_disjoint _ 0 1008 1008 96 (frame_valid c)
      (by decide) (by change 1008 + 96 ≤ 1160; decide) p ⟨stack, cells⟩

end Crypto.BlsFp2Inverse.X86_64
