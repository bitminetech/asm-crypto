import Proofs.BlsFp2Mul.X86Call
import Proofs.BlsFp2Mul.ScalarTransition

namespace Crypto.BlsFp2Mul.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Poly1305.X86_64 (enteredCaller entered_caller_state)

def layout (s : Cpu) : Layout :=
  ⟨s.regs.get .rdi, s.regs.get .rsi, s.regs.get .rdx, s.regs.get .rsp - 248#64⟩

def wrapperSlot (s : Cpu) : Region := temporaryRegion (layout s).work

def childSpill (s : Cpu) : Region := ⟨(stackRegion s).base, 64⟩

def nestedLink (s : Cpu) : Region := slice (stackRegion s) 56 8

theorem wrapper_offset (s : Cpu) : (layout s).work = (stackRegion s).base + 64#64 := by
  change s.regs.get .rsp - 248#64 = (s.regs.get .rsp - 312#64) + 64#64
  bv_omega

theorem wrapper_region (s : Cpu) : wrapperSlot s = slice (stackRegion s) 64 192 := by
  simp [wrapperSlot, temporaryRegion, slice, wrapper_offset]

theorem wrapper_in_stack {base : Val} (c : Invocation base) (p : Val) :
    (wrapperSlot c.cpu).Contains p → (stackRegion c.cpu).Contains p := by
  rw [wrapper_region]
  exact slice_inside _ 64 192 c.stackValid (by change _ ≤ 312; decide) (by decide) _

theorem layout_valid {base : Val} (c : Invocation base) : (layout c.cpu).Valid := by
  refine ⟨c.leftValid, c.rightValid, c.outputValid, ?_, ?_, ?_, ?_⟩
  · change (wrapperSlot c.cpu).Valid
    rw [wrapper_region]
    exact slice_valid _ 64 192 c.stackValid (by change _ ≤ 312; decide) (by decide)
  · exact fun p both => c.stackLeft p ⟨wrapper_in_stack c p both.1, both.2⟩
  · exact fun p both => c.stackRight p ⟨wrapper_in_stack c p both.1, both.2⟩
  · exact fun p both => c.stackOutput p ⟨wrapper_in_stack c p both.1, both.2⟩

structure Pointers (start curr : Cpu) : Prop where
  output : curr.regs.get .rbx = (layout start).destination
  left : curr.regs.get .rbp = (layout start).left
  right : curr.regs.get .r12 = (layout start).right
  work : curr.regs.get .rsp = (layout start).work

theorem from_capture (s : Cpu) (live : s.ms = none) : Pointers s (execute savePointers s) := by
  rw [capture s live]
  obtain ⟨_, _, regs, _⟩ := entered_caller_state s 200#64 7
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [captured, layout, regs, Regs.get_set_same, Regs.get_set_ne,
      Crypto.Poly1305.X86_64.callerStack, BitVec.sub_sub]

theorem Pointers.resolve {start curr : Cpu} (ptrs : Pointers start curr) (addr : Address) :
    resolved curr addr = (layout start).resolve addr := by
  cases addr <;> simp_all only [resolved, Layout.resolve, ptrs.output, ptrs.left, ptrs.right, ptrs.work]

theorem result_field {base : Val} (c : Invocation base) (site : CallSite) :
    (fieldRegion ((layout c.cpu).resolve site.arguments.destination)).Valid := by
  have valid := layout_valid c
  cases site
  · exact slot_valid valid 0
  · exact slot_valid valid 1
  · exact slot_valid valid 2
  · exact slot_valid valid 3
  · exact slot_valid valid 2
  · exact slot_valid valid 2
  · exact slot_valid valid 2
  · exact coeff_valid _ valid.output 0

private theorem left_bytes {base : Val} (c : Invocation base) (off j : Nat) (fit : off+j < 96) :
    canonical ((layout c.cpu).left + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((layout c.cpu).left + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact c.readLeft _ (caller_region_contains_offset _ c.leftValid _ fit)

private theorem right_bytes {base : Val} (c : Invocation base) (off j : Nat) (fit : off+j < 96) :
    canonical ((layout c.cpu).right + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((layout c.cpu).right + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact c.readRight _ (caller_region_contains_offset _ c.rightValid _ fit)

private theorem stack_byte {base : Val} (c : Invocation base) (off j : Nat) (fit : off+j < 192) :
    (stackRegion c.cpu).Contains ((layout c.cpu).work + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact wrapper_in_stack c _ (caller_region_contains_offset _ (layout_valid c).scratch _ fit)

private theorem scratch_bytes {base : Val} (c : Invocation base) (off j : Nat) (fit : off+j < 192) :
    canonical ((layout c.cpu).work + BitVec.ofNat 64 off + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((layout c.cpu).work + BitVec.ofNat 64 off + BitVec.ofNat 64 j) :=
  c.readStack _ (stack_byte c off j fit)

theorem operand_bytes {base : Val} (c : Invocation base) (site : CallSite) (j : Nat) (fit : j < 48) :
    (canonical ((layout c.cpu).resolve site.arguments.left + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((layout c.cpu).resolve site.arguments.left + BitVec.ofNat 64 j)) ∧
    (canonical ((layout c.cpu).resolve site.arguments.right + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((layout c.cpu).resolve site.arguments.right + BitVec.ofNat 64 j)) := by
  cases site
  · exact ⟨left_bytes c 0 j (by omega), right_bytes c 0 j (by omega)⟩
  · exact ⟨left_bytes c 48 j (by omega), right_bytes c 48 j (by omega)⟩
  · exact ⟨left_bytes c 0 j (by omega), left_bytes c 48 j (by omega)⟩
  · exact ⟨right_bytes c 0 j (by omega), right_bytes c 48 j (by omega)⟩
  · exact ⟨scratch_bytes c 96 j (by omega), scratch_bytes c 144 j (by omega)⟩
  · exact ⟨scratch_bytes c 96 j (by omega), scratch_bytes c 0 j (by omega)⟩
  · exact ⟨scratch_bytes c 96 j (by omega), scratch_bytes c 48 j (by omega)⟩
  · exact ⟨scratch_bytes c 0 j (by omega), scratch_bytes c 48 j (by omega)⟩

theorem result_bytes {base : Val} (c : Invocation base) (site : CallSite) (j : Nat) (fit : j < 48) :
    canonical ((layout c.cpu).resolve site.arguments.destination + BitVec.ofNat 64 j) = true ∧
      c.authority.writable ((layout c.cpu).resolve site.arguments.destination + BitVec.ofNat 64 j) := by
  have one (off : Nat) (fits : off+j < 192) :=
    c.writeStack _ (stack_byte c off j fits)
  cases site
  · exact one 0 (by omega)
  · exact one 48 (by omega)
  · exact one 96 (by omega)
  · exact one 144 (by omega)
  · exact one 96 (by omega)
  · exact one 96 (by omega)
  · exact one 96 (by omega)
  · change canonical ((outputRegion c.cpu).base + 0#64 + BitVec.ofNat 64 j) = true ∧
      c.authority.writable ((outputRegion c.cpu).base + 0#64 + BitVec.ofNat 64 j)
    rw [BitVec.add_zero]
    exact c.writeOutput _ (caller_region_contains_offset _ c.outputValid _ (by change j < 96; omega))

theorem preliminary_bytes {base : Val} (c : Invocation base) (site : CallSite) (early : site ≠ .realDifference)
    (j : Nat) (fit : j < 48) :
    canonical ((layout c.cpu).resolve site.arguments.destination + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((layout c.cpu).resolve site.arguments.destination + BitVec.ofNat 64 j) := by
  cases site
  · exact scratch_bytes c 0 j (by omega)
  · exact scratch_bytes c 48 j (by omega)
  · exact scratch_bytes c 96 j (by omega)
  · exact scratch_bytes c 144 j (by omega)
  · exact scratch_bytes c 96 j (by omega)
  · exact scratch_bytes c 96 j (by omega)
  · exact scratch_bytes c 96 j (by omega)
  · exact False.elim (early rfl)

theorem nested_offset (s : Cpu) : (layout s).work - 8#64 = (nestedLink s).base := by
  change (s.regs.get .rsp - 248#64) - 8#64 = (s.regs.get .rsp - 312#64) + 56#64
  bv_omega

theorem nested_read {base : Val} (c : Invocation base) (j : Nat) (fits : j < 8) :
    canonical ((nestedLink c.cpu).base + BitVec.ofNat 64 j) = true ∧
      c.authority.readable ((nestedLink c.cpu).base + BitVec.ofNat 64 j) :=
  c.readStack _ (slice_inside _ 56 8 c.stackValid (by change _ ≤ 312; decide) (by decide) _
    (caller_region_contains_offset _ (slice_valid _ 56 8 c.stackValid (by change _ ≤ 312; decide) (by decide)) _ fits))

theorem nested_write {base : Val} (c : Invocation base) (j : Nat) (fits : j < 8) :
    canonical ((nestedLink c.cpu).base + BitVec.ofNat 64 j) = true ∧
      c.authority.writable ((nestedLink c.cpu).base + BitVec.ofNat 64 j) :=
  c.writeStack _ (slice_inside _ 56 8 c.stackValid (by change _ ≤ 312; decide) (by decide) _
    (caller_region_contains_offset _ (slice_valid _ 56 8 c.stackValid (by change _ ≤ 312; decide) (by decide)) _ fits))

end Crypto.BlsFp2Mul.X86_64
