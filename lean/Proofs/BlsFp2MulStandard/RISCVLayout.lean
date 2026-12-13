import Proofs.BlsFp2MulStandard.RISCVInvocation
import Proofs.BlsFp2MulStandard.RISCVCall

namespace Crypto.BlsFp2MulStandard.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp2Mul (fieldRegion pairRegion temporaryRegion coeff_inside slot_inside)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def layout (s : CPU) : BlsFp2Mul.Layout := ⟨s.reg 12, s.reg 10, s.reg 11, s.reg 2 - 224#64⟩

def childSpill (s : CPU) : Region := slice (stack s) 0 80

abbrev wrapperSlot (s : CPU) : Region := temporaryRegion (layout s).work

theorem scratch_offset (s : CPU) : (layout s).work = (stack s).base + 80#64 := by
  change s.reg 2 - 224#64 = s.reg 2 - 304#64 + 80#64
  bv_omega

theorem scratch_region (s : CPU) : wrapperSlot s = slice (stack s) 80 192 := by
  unfold wrapperSlot temporaryRegion
  rw [scratch_offset]
  rfl

theorem scratch_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (wrapperSlot c.cpu).Contains p → (stack c.cpu).Contains p := by
  rw [scratch_region]
  exact slice_inside _ _ _ c.stackValid (by change _ ≤ 304; decide) (by decide) p

theorem child_valid {base : Addr} (c : Invocation base) : (childSpill c.cpu).Valid :=
  slice_valid _ 0 80 c.stackValid (by change _ ≤ 304; decide) (by decide)

theorem child_contained {base : Addr} (c : Invocation base) (p : Addr) :
    (childSpill c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ 0 80 c.stackValid (by change _ ≤ 304; decide) (by decide) p

theorem child_apart_work {base : Addr} (c : Invocation base) :
    (childSpill c.cpu).Disjoint (wrapperSlot c.cpu) := by
  rw [childSpill, scratch_region]
  exact slices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change _ ≤ 304; decide) (by decide) (by decide)

theorem layout_storage {base : Addr} (c : Invocation base) :
    Storage (layout c.cpu) (childSpill c.cpu) := by
  refine ⟨⟨c.leftValid, c.rightValid, c.resultValid, ?_, ?_, ?_, ?_⟩, c.outputLeft, c.outputRight,
    ?_, ?_, ?_, child_apart_work c⟩
  · rw [show temporaryRegion (layout c.cpu).work = wrapperSlot c.cpu from rfl, scratch_region]
    exact slice_valid _ _ _ c.stackValid (by change _ ≤ 304; decide) (by decide)
  · exact fun p both => c.stackSepLeft p ⟨scratch_inside c p both.1, both.2⟩
  · exact fun p both => c.stackSepRight p ⟨scratch_inside c p both.1, both.2⟩
  · exact fun p both => c.stackSepResult p ⟨scratch_inside c p both.1, both.2⟩
  · exact fun p both => c.stackSepLeft p ⟨child_contained c p both.1, both.2⟩
  · exact fun p both => c.stackSepRight p ⟨child_contained c p both.1, both.2⟩
  · exact fun p both => c.stackSepResult p ⟨child_contained c p both.1, both.2⟩

abbrev fieldAt (s : CPU) (slot : Slot) : Region := fieldRegion (Crypto.BlsFp2MulStandard.address (layout s) slot)

theorem result_field {base : Addr} (c : Invocation base) (site : Site) :
    (fieldAt c.cpu site.arguments.result).Valid :=
  (layout_storage c).fieldValid _ (write_tracked site)

theorem operand_fields {base : Addr} (c : Invocation base) (site : Site) :
    (fieldAt c.cpu site.arguments.left).Valid ∧ (fieldAt c.cpu site.arguments.right).Valid :=
  ⟨(layout_storage c).fieldValid _ (operands_tracked site).1, (layout_storage c).fieldValid _ (operands_tracked site).2⟩

theorem child_apart_operands {base : Addr} (c : Invocation base) (site : Site) :
    (childSpill c.cpu).Disjoint (fieldAt c.cpu site.arguments.left) ∧
    (childSpill c.cpu).Disjoint (fieldAt c.cpu site.arguments.right) :=
  ⟨(layout_storage c).fieldSafe _ (operands_tracked site).1, (layout_storage c).fieldSafe _ (operands_tracked site).2⟩

theorem child_apart_destination {base : Addr} (c : Invocation base) (site : Site) :
    (childSpill c.cpu).Disjoint (fieldAt c.cpu site.arguments.result) :=
  (layout_storage c).fieldSafe _ (write_tracked site)


structure Pointers (start curr : CPU) : Prop where
  output : curr.reg 9 = (layout start).destination
  left : curr.reg 18 = (layout start).left
  right : curr.reg 19 = (layout start).right
  scratch : curr.reg 2 = (layout start).work

theorem Pointers.resolve {s curr : CPU} (ptrs : Pointers s curr) (slot : Slot) :
    resolved curr slot = Crypto.BlsFp2MulStandard.address (layout s) slot := by
  cases slot <;> simp only [resolved, Crypto.BlsFp2MulStandard.address,
    ptrs.output, ptrs.left, ptrs.right, ptrs.scratch]

theorem capture_pointers (s : CPU) : Pointers s (Crypto.AES128CTR.RISCV64.runDecoded capture s) :=
  ⟨(captured s).result, (captured s).left, (captured s).right, (captured s).stack⟩

end Crypto.BlsFp2MulStandard.RISCV64
