import Proofs.BlsFp2SignBit.ARMStandardComponentRun

namespace Crypto.BlsFp2SignBit.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

variable {base : Word} {c : Invocation base} {s t : State} {upper : Bool} {g : ChildPoint c upper s}

theorem frame_extent (c : Invocation base) : (savedFrame c.cpu).Valid :=
  slice_valid c.stackValid (by decide) (by change 320 + 96 ≤ 432; decide)

theorem saved_frame_address (s : State) : (savedFrame s).base = s.sp - 112#64 := by
  simp [savedFrame, slice, stackRegion, componentStackBytes, BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem frame_byte (result : ComponentResult g t) (p : Word)
    (inside : (savedFrame c.cpu).Contains p) : t.mem.cells p = s.mem.cells p := by
  apply result.cells
  intro h
  rcases h with stack | slot
  · rw [g.stack_region] at stack
    have apart : (childStack c.cpu).Disjoint (savedFrame c.cpu) :=
      slice_disjoint c.stackValid (by change 0 < 432; decide) (by change 320 < 432; decide) (by decide)
    exact apart p ⟨stack, inside⟩
  · rw [g.output_region] at slot
    have apart : (savedFrame c.cpu).Disjoint (signSlot c.cpu upper) := by
      apply slice_disjoint c.stackValid (by change 320 < 432; decide)
      · cases upper <;> simp [stackRegion]
      · cases upper <;> decide
    exact apart p ⟨inside, slot⟩

theorem frame_word (result : ComponentResult g t) (i : Fin 12) :
    t.mem.read64 ((savedFrame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 ((savedFrame c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
  apply read64_eq_of_cells
  intro byte
  apply frame_byte result
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ (frame_extent c) _ (by
    change 8 * i.val + byte.val < 96
    have left := i.isLt
    have right := byte.isLt
    omega)

theorem low_retained {g : ChildPoint c true s} (result : ComponentResult g t) :
    t.mem.read64 (signSlot c.cpu false).base = s.mem.read64 (signSlot c.cpu false).base := by
  have extent : (signSlot c.cpu false).Valid :=
    slice_valid c.stackValid (by decide) (by change 416 + 8 ≤ 432; decide)
  apply read64_eq_of_cells
  intro byte
  let p := (signSlot c.cpu false).base + BitVec.ofNat 64 byte.val
  have inLow : (signSlot c.cpu false).Contains p := caller_region_contains_offset _ extent _ byte.isLt
  apply result.cells p
  intro h
  rcases h with stack | slot
  · rw [g.stack_region] at stack
    have apart : (childStack c.cpu).Disjoint (signSlot c.cpu false) :=
      slice_disjoint c.stackValid (by change 0 < 432; decide) (by change 416 < 432; decide) (by decide)
    exact apart p ⟨stack, inLow⟩
  · rw [g.output_region] at slot
    have apart : (signSlot c.cpu false).Disjoint (signSlot c.cpu true) :=
      slice_disjoint c.stackValid (by change 416 < 432; decide) (by change 424 < 432; decide) (by decide)
    exact apart p ⟨inLow, slot⟩

end Crypto.BlsFp2SignBit.ARM64.StandardCall
