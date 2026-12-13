import Proofs.BlsFp2SquareStandard.X86Call
import Proofs.BlsFp2Mul.X86ScalarRegisters

namespace Crypto.BlsFp2SquareStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.BlsFpMul.X86_64 (pushed savedBase savedMemory pushed_memory)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

open Crypto.BlsFp2Mul (fieldRegion temporaryRegion slotAddress slot_inside)

def childSpill (s : Cpu) := (layout s).leafSpill

abbrev wrapperSlot (s : Cpu) := temporaryRegion (layout s).scratch

theorem child_region (s : Cpu) : childSpill s = slice (stackRegion s) 0 64 := by
  rfl

theorem child_valid {sha : Bool} {base : Val} (c : Invocation sha base) : (childSpill c.cpu).Valid := by
  rw [child_region]
  exact slice_valid _ 0 64 c.stackValid (by change _ ≤ 312; decide) (by decide)

theorem child_contained {sha : Bool} {base : Val} (c : Invocation sha base) (p : Val) :
    (childSpill c.cpu).Contains p → (stackRegion c.cpu).Contains p := by
  rw [child_region]
  exact slice_inside _ 0 64 c.stackValid (by change _ ≤ 312; decide) (by decide) _

theorem child_apart_work {sha : Bool} {base : Val} (c : Invocation sha base) :
    (childSpill c.cpu).Disjoint (wrapperSlot c.cpu) := by
  rw [child_region, wrapperSlot, scratch_region]
  exact slices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change _ ≤ 312; decide) (by decide) (by decide)

theorem child_slot {sha : Bool} {base : Val} (c : Invocation sha base) (slot : Fin 4) :
    (childSpill c.cpu).Disjoint (fieldRegion (scratchAddress (layout c.cpu) slot)) :=
  fun p both => child_apart_work c p ⟨both.1, slot_inside (layout_valid c).asMul slot _ both.2⟩

theorem child_base {sha : Bool} {start curr : Cpu} (site : Site) (ready : CallReady sha site start curr)
    (ptrs : Pointers start curr) : savedBase (actualEntry site start curr) = (childSpill start).base := by
  rw [savedBase, ready.stack, ptrs.scratch]
  change (start.regs.get .rsp - 248#64) - 8#64 - 56#64 = start.regs.get .rsp - 312#64 + 0#64
  bv_omega

theorem frame_stack {sha : Bool} {start curr : Cpu} (site : Site) (ready : CallReady sha site start curr)
    (ptrs : Pointers start curr) : Crypto.BlsFpMul.X86_64.stackRegion (actualEntry site start curr) = childSpill start := by
  unfold Crypto.BlsFpMul.X86_64.stackRegion
  rw [child_base site ready ptrs]
  rfl

private theorem offset_write {sha : Bool} {base : Val} (c : Invocation sha base) (m : Arm64.Memory) (i : Nat)
    (fit : i+8 ≤ 64) (p word : Val) (outside : ¬ (childSpill c.cpu).Contains p) :
    (m.write64 ((childSpill c.cpu).base + BitVec.ofNat 64 i) word).cells p = m.cells p := by
  apply write64_cells_outside
  have region : (slice (childSpill c.cpu) i 8).Valid :=
    slice_valid _ _ _ (child_valid c) fit (by decide)
  apply caller_outside_delta _ region
  intro hit
  exact outside (slice_inside _ _ _ (child_valid c) fit (by decide) _ hit)

theorem call_memory_frame {sha : Bool} {base : Val} (c : Invocation sha base) {curr : Cpu} (site : Site)
    (ready : CallReady sha site c.cpu curr) (ptrs : Pointers c.cpu curr) (p : Val)
    (outside : ¬ (childSpill c.cpu).Contains p) :
    (byteView (actualEntry site c.cpu curr).mem).cells p = (byteView curr.mem).cells p := by
  rw [ready.memory, ptrs.scratch, nested_offset, byteView_write64]
  have slot : (nestedLink c.cpu).base = (childSpill c.cpu).base + BitVec.ofNat 64 56 := by
    simp [nestedLink, childSpill, layout, slice]
  rw [slot]
  change ((byteView curr.mem).write64 ((childSpill c.cpu).base + BitVec.ofNat 64 56)
    (x86Resume site c.cpu.rip)).cells p = _
  exact offset_write c _ 56 (by decide) _ _ outside

set_option maxRecDepth 15000 in
theorem pushed_memory_frame {sha : Bool} {base : Val} (c : Invocation sha base) {curr : Cpu} (site : Site)
    (ready : CallReady sha site c.cpu curr) (ptrs : Pointers c.cpu curr) (p : Val)
    (outside : ¬ (childSpill c.cpu).Contains p) :
    (byteView (pushed (actualEntry site c.cpu curr)).mem).cells p =
      (byteView (actualEntry site c.cpu curr).mem).cells p := by
  rw [pushed_memory, savedMemory, child_base site ready ptrs]
  simp only [byteView_write64]
  have kept (m : Arm64.Memory) (i : Nat) (fit : i+8 ≤ 64) (word : Val) :
      (m.write64 ((childSpill c.cpu).base + BitVec.ofNat 64 i) word).cells p = m.cells p :=
    offset_write c m i fit p word outside
  have zero (m : Arm64.Memory) (w : Val) : (m.write64 (childSpill c.cpu).base w).cells p = m.cells p := by
    simpa only [BitVec.add_zero] using kept m 0 (by decide) w
  rw [zero, kept _ 8 (by decide), kept _ 16 (by decide),
    kept _ 24 (by decide), kept _ 32 (by decide), kept _ 40 (by decide), kept _ 48 (by decide)]

end Crypto.BlsFp2SquareStandard.X86_64
