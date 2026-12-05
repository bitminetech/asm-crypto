import Proofs.BlsFp2Mul.RISCVCall
import Proofs.BlsFp2Mul.ScalarTransition

namespace Crypto.BlsFp2Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def layout (s : CPU) : Layout := ⟨s.reg 10, s.reg 11, s.reg 12, s.reg 2 - 304#64⟩

def wrapperSlot (s : CPU) : Region := temporaryRegion (layout s).work

def childSpill (s : CPU) : Region := ⟨(stack s).base, 80⟩

theorem wrapper_offset (s : CPU) : (layout s).work = (stack s).base + 80#64 := by
  unfold layout stack
  change s.reg 2 - 304#64 = (s.reg 2 - 384#64) + 80#64
  bv_omega

theorem wrapper_region (s : CPU) : wrapperSlot s = slice (stack s) 80 192 := by
  simp [wrapperSlot, temporaryRegion, slice, wrapper_offset]

theorem wrapper_in_stack {base : Addr} (c : Invocation base) (p : Addr) :
    (wrapperSlot c.cpu).Contains p → (stack c.cpu).Contains p := by
  rw [wrapper_region]
  exact slice_inside _ 80 192 c.stackValid (by change _ ≤ 384; decide) (by decide) _

theorem layout_valid {base : Addr} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.leftValid, c.rightValid, c.resultValid, ?_, ?_, ?_, ?_⟩
  · change (wrapperSlot c.cpu).Valid
    rw [wrapper_region]
    exact slice_valid _ 80 192 c.stackValid (by change _ ≤ 384; decide) (by decide)
  · exact fun p both => c.stackSepLeft p ⟨wrapper_in_stack c p both.1, both.2⟩
  · exact fun p both => c.stackSepRight p ⟨wrapper_in_stack c p both.1, both.2⟩
  · exact fun p both => c.stackSepResult p ⟨wrapper_in_stack c p both.1, both.2⟩

structure Pointers (start curr : CPU) : Prop where
  output : curr.reg 9 = (layout start).destination
  left : curr.reg 18 = (layout start).left
  right : curr.reg 19 = (layout start).right
  work : curr.reg 2 = (layout start).work

theorem from_capture (s : CPU) : Pointers s (Crypto.AES128CTR.RISCV64.runDecoded savePointers s) := by
  have h := capture s
  exact ⟨h.result, h.left, h.right, h.stack⟩

theorem Pointers.resolve {start curr : CPU} (ptrs : Pointers start curr) (addr : Address) :
    resolved curr addr = (layout start).resolve addr := by
  cases addr <;> simp_all only [resolved, Layout.resolve, ptrs.output, ptrs.left, ptrs.right, ptrs.work]

private theorem left_window {s curr : CPU} (p : Permissions s curr) (off loc : Nat)
    (startAlign : off % 8 = 0) (alignment : loc % 8 = 0) (fits : off+loc+8 ≤ 96) :
    (Access.read (((layout s).left + BitVec.ofNat 64 off) + BitVec.ofNat 64 loc) .double).permitted curr.mem = true := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact p.left _ (by omega) fits

private theorem right_window {s curr : CPU} (p : Permissions s curr) (off loc : Nat)
    (startAlign : off % 8 = 0) (alignment : loc % 8 = 0) (fits : off+loc+8 ≤ 96) :
    (Access.read (((layout s).right + BitVec.ofNat 64 off) + BitVec.ofNat 64 loc) .double).permitted curr.mem = true := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact p.right _ (by omega) fits

private theorem scratch_window {s curr : CPU} (p : Permissions s curr) (off loc : Nat)
    (startAlign : off % 8 = 0) (alignment : loc % 8 = 0) (fits : off+loc+8 ≤ 192) :
    (Access.read (((layout s).work + BitVec.ofNat 64 off) + BitVec.ofNat 64 loc) .double).permitted curr.mem = true := by
  rw [wrapper_offset, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← show BitVec.ofNat 64 80 = 80#64 by rfl, ← BitVec.ofNat_add]
  exact p.stackRead _ (by omega) (by change _ ≤ 384; omega)

theorem operand_windows {s curr : CPU} (p : Permissions s curr) (site : CallSite) (off : Nat)
    (alignment : off % 8 = 0) (fits : off+8 ≤ 48) :
    (Access.read (((layout s).resolve site.arguments.left) + BitVec.ofNat 64 off) .double).permitted curr.mem = true ∧
    (Access.read (((layout s).resolve site.arguments.right) + BitVec.ofNat 64 off) .double).permitted curr.mem = true := by
  cases site
  · exact ⟨left_window p 0 off (by decide) alignment (by omega), right_window p 0 off (by decide) alignment (by omega)⟩
  · exact ⟨left_window p 48 off (by decide) alignment (by omega), right_window p 48 off (by decide) alignment (by omega)⟩
  · exact ⟨left_window p 0 off (by decide) alignment (by omega), left_window p 48 off (by decide) alignment (by omega)⟩
  · exact ⟨right_window p 0 off (by decide) alignment (by omega), right_window p 48 off (by decide) alignment (by omega)⟩
  · exact ⟨scratch_window p 96 off (by decide) alignment (by omega), scratch_window p 144 off (by decide) alignment (by omega)⟩
  · exact ⟨scratch_window p 96 off (by decide) alignment (by omega), scratch_window p 0 off (by decide) alignment (by omega)⟩
  · exact ⟨scratch_window p 96 off (by decide) alignment (by omega), scratch_window p 48 off (by decide) alignment (by omega)⟩
  · exact ⟨scratch_window p 0 off (by decide) alignment (by omega), scratch_window p 48 off (by decide) alignment (by omega)⟩

private theorem scratch_output {s curr : CPU} (p : Permissions s curr) (off loc : Nat)
    (first : off % 8 = 0) (next : loc % 8 = 0) (within : off+loc+8 ≤ 192) :
    (Access.write (((layout s).work + BitVec.ofNat 64 off) + BitVec.ofNat 64 loc) .double).permitted curr.mem = true := by
  rw [wrapper_offset, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [← show BitVec.ofNat 64 80 = 80#64 by rfl, ← BitVec.ofNat_add]
  exact p.stackWrite _ (by omega) (by change _ ≤ 384; omega)

theorem result_window {s curr : CPU} (p : Permissions s curr) (site : CallSite) (off : Nat)
    (alignment : off % 8 = 0) (fits : off+8 ≤ 48) :
    (Access.write (((layout s).resolve site.arguments.destination) + BitVec.ofNat 64 off) .double).permitted curr.mem = true := by
  cases site
  · exact scratch_output p 0 _ (by decide) alignment (by omega)
  · exact scratch_output p 48 _ (by decide) alignment (by omega)
  · exact scratch_output p 96 _ (by decide) alignment (by omega)
  · exact scratch_output p 144 _ (by decide) alignment (by omega)
  · exact scratch_output p 96 _ (by decide) alignment (by omega)
  · exact scratch_output p 96 _ (by decide) alignment (by omega)
  · exact scratch_output p 96 _ (by decide) alignment (by omega)
  · change (Access.write (s.reg 10 + 0#64 + BitVec.ofNat 64 off) .double).permitted curr.mem = true
    rw [BitVec.add_zero]
    exact p.result _ alignment (by change _ ≤ 96; omega)

end Crypto.BlsFp2Mul.RISCV64
