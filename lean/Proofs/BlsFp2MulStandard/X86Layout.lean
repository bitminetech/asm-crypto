import Proofs.BlsFp2MulStandard.X86Call

namespace Crypto.BlsFp2MulStandard.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp2Mul (fieldRegion pairRegion temporaryRegion coeff_inside slot_inside)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def childSpill (s : Cpu) : Region := slice (stackRegion s) 0 64

abbrev wrapperSlot (s : Cpu) : Region := temporaryRegion (layout s).work

theorem scratch_offset (s : Cpu) : (layout s).work = (stackRegion s).base + 64#64 := by
  change s.regs.get .rsp - 248#64 = s.regs.get .rsp - 312#64 + 64#64
  bv_omega

theorem scratch_region (s : Cpu) : wrapperSlot s = slice (stackRegion s) 64 192 := by
  unfold wrapperSlot temporaryRegion
  rw [scratch_offset]
  rfl

theorem scratch_inside {sha : Bool} {base : Val} (c : Invocation sha base) (p : Val) :
    (wrapperSlot c.cpu).Contains p → (stackRegion c.cpu).Contains p := by
  rw [scratch_region]
  exact slice_inside _ _ _ c.stackValid (by change _ ≤ 312; decide) (by decide) p

theorem child_valid {sha : Bool} {base : Val} (c : Invocation sha base) : (childSpill c.cpu).Valid :=
  slice_valid _ 0 64 c.stackValid (by change _ ≤ 312; decide) (by decide)

theorem child_contained {sha : Bool} {base : Val} (c : Invocation sha base) (p : Val) :
    (childSpill c.cpu).Contains p → (stackRegion c.cpu).Contains p :=
  slice_inside _ 0 64 c.stackValid (by change _ ≤ 312; decide) (by decide) p

theorem child_apart_work {sha : Bool} {base : Val} (c : Invocation sha base) :
    (childSpill c.cpu).Disjoint (wrapperSlot c.cpu) := by
  rw [childSpill, scratch_region]
  exact slices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change _ ≤ 312; decide) (by decide) (by decide)

theorem layout_storage {sha : Bool} {base : Val} (c : Invocation sha base) :
    Storage (layout c.cpu) (childSpill c.cpu) := by
  refine ⟨⟨c.leftValid, c.rightValid, c.outputValid, ?_, ?_, ?_, ?_⟩, c.outputLeft, c.outputRight,
    ?_, ?_, ?_, child_apart_work c⟩
  · rw [show temporaryRegion (layout c.cpu).work = wrapperSlot c.cpu from rfl, scratch_region]
    exact slice_valid _ _ _ c.stackValid (by change _ ≤ 312; decide) (by decide)
  · exact fun p both => c.stackLeft p ⟨scratch_inside c p both.1, both.2⟩
  · exact fun p both => c.stackRight p ⟨scratch_inside c p both.1, both.2⟩
  · exact fun p both => c.stackOutput p ⟨scratch_inside c p both.1, both.2⟩
  · exact fun p both => c.stackLeft p ⟨child_contained c p both.1, both.2⟩
  · exact fun p both => c.stackRight p ⟨child_contained c p both.1, both.2⟩
  · exact fun p both => c.stackOutput p ⟨child_contained c p both.1, both.2⟩

abbrev fieldAt (s : Cpu) (slot : Slot) : Region := fieldRegion (Crypto.BlsFp2MulStandard.address (layout s) slot)

theorem result_field {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) :
    (fieldAt c.cpu site.arguments.result).Valid :=
  (layout_storage c).fieldValid _ (write_tracked site)

theorem operand_fields {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) :
    (fieldAt c.cpu site.arguments.left).Valid ∧ (fieldAt c.cpu site.arguments.right).Valid :=
  ⟨(layout_storage c).fieldValid _ (operands_tracked site).1, (layout_storage c).fieldValid _ (operands_tracked site).2⟩

theorem child_apart_operands {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) :
    (childSpill c.cpu).Disjoint (fieldAt c.cpu site.arguments.left) ∧
    (childSpill c.cpu).Disjoint (fieldAt c.cpu site.arguments.right) :=
  ⟨(layout_storage c).fieldSafe _ (operands_tracked site).1, (layout_storage c).fieldSafe _ (operands_tracked site).2⟩

theorem child_apart_destination {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) :
    (childSpill c.cpu).Disjoint (fieldAt c.cpu site.arguments.result) :=
  (layout_storage c).fieldSafe _ (write_tracked site)

theorem in_result_region {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) (q : Val)
    (hit : (fieldAt c.cpu site.arguments.result).Contains q) :
    (wrapperSlot c.cpu).Contains q ∨ (outputRegion c.cpu).Contains q := by
  generalize equation : site.arguments.result = slot at hit
  have kind := result_slot site
  rw [equation] at kind
  cases kind with
  | temp i => exact .inl (slot_inside (layout_storage c).valid i q hit)
  | result i => exact .inr (coeff_inside _ c.outputValid i q hit)

private theorem read_left {sha : Bool} {base : Val} (c : Invocation sha base) (i : Fin 2) (j : Nat) (fit : j < 48) :
    let p := (fieldAt c.cpu (.left (48 * i.val))).base + BitVec.ofNat 64 j
    canonical p = true ∧ c.authority.readable p := by
  apply c.readLeft
  apply coeff_inside _ c.leftValid i
  exact caller_region_contains_offset _ (Crypto.BlsFp2Mul.coeff_valid _ c.leftValid i) j fit

private theorem read_right {sha : Bool} {base : Val} (c : Invocation sha base) (i : Fin 2) (j : Nat) (fit : j < 48) :
    let p := (fieldAt c.cpu (.right (48 * i.val))).base + BitVec.ofNat 64 j
    canonical p = true ∧ c.authority.readable p := by
  apply c.readRight
  apply coeff_inside _ c.rightValid i
  exact caller_region_contains_offset _ (Crypto.BlsFp2Mul.coeff_valid _ c.rightValid i) j fit

private theorem read_scratch {sha : Bool} {base : Val} (c : Invocation sha base) (i : Fin 4) (j : Nat) (fit : j < 48) :
    let p := (fieldAt c.cpu (.temporary (48 * i.val))).base + BitVec.ofNat 64 j
    canonical p = true ∧ c.authority.readable p := by
  apply c.readStack
  apply scratch_inside c
  apply slot_inside (layout_storage c).valid i
  exact caller_region_contains_offset _ (Crypto.BlsFp2Mul.slot_valid (layout_storage c).valid i) j fit

theorem operand_bytes {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) (j : Nat) (fit : j < 48) :
    let a := (fieldAt c.cpu site.arguments.left).base + BitVec.ofNat 64 j
    let b := (fieldAt c.cpu site.arguments.right).base + BitVec.ofNat 64 j
    (canonical a = true ∧ c.authority.readable a) ∧ (canonical b = true ∧ c.authority.readable b) := by
  cases site
  · exact ⟨read_left c 0 j fit, read_left c 1 j fit⟩
  · exact ⟨read_right c 0 j fit, read_right c 1 j fit⟩
  · exact ⟨read_scratch c 0 j fit, read_scratch c 1 j fit⟩
  · exact ⟨read_left c 0 j fit, read_right c 0 j fit⟩
  · exact ⟨read_left c 1 j fit, read_right c 1 j fit⟩
  · exact ⟨read_scratch c 2 j fit, read_scratch c 0 j fit⟩
  · exact ⟨read_scratch c 3 j fit, read_scratch c 1 j fit⟩
  · exact ⟨read_scratch c 0 j fit, read_scratch c 1 j fit⟩

theorem result_bytes {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) (j : Nat) (fit : j < 48) :
    let p := (fieldAt c.cpu site.arguments.result).base + BitVec.ofNat 64 j
    canonical p = true ∧ c.authority.writable p := by
  intro p
  have hit := caller_region_contains_offset _ (result_field c site) j fit
  rcases in_result_region c site p hit with work | out
  · exact c.writeStack p (scratch_inside c p work)
  · exact c.writeOutput p out

theorem preliminary_bytes {sha : Bool} {base : Val} (c : Invocation sha base) (site : Site) (op : site.op = .add)
    (j : Nat) (fit : j < 48) :
    let p := (fieldAt c.cpu site.arguments.result).base + BitVec.ofNat 64 j
    canonical p = true ∧ c.authority.readable p := by
  cases site <;> simp only [Site.op, reduceCtorEq] at op
  · exact read_scratch c 0 j fit
  · exact read_scratch c 1 j fit

end Crypto.BlsFp2MulStandard.X86_64
