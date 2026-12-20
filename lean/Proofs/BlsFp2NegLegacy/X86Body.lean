import Proofs.BlsFp2NegLegacy.X86Entry

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
namespace Crypto.BlsFp2NegLegacy.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.BlsFp2Add.ARM64 (fieldRegion readCoefficients)
open Crypto.BlsFp12Conjugate (copied_outside slice slice_inside slice_valid slices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.BlsFp2MulNr.X86_64 (input output temporary)
open Crypto.BlsFp2Neg.X86_64 (argOffset)

structure Boundary (adx : Bool) (s : Cpu) : Prop extends
    Frame (byteView s.mem) (stack s) (temporary s) (input s) (output s) (pool adx s.rip) where
  live : s.ms = none
  linkValid : (outerLink s).Valid
  stackLink : (stack s).Disjoint (outerLink s)
  outputLink : (fieldRegion (Crypto.BlsFp2MulNr.X86_64.output s)).Disjoint (outerLink s)
  target : canonical (callee adx s.rip) = true
  back : ∀ high, canonical (resume high s.rip) = true
  returnCanonical : canonical (s.mem.readSize .q (outerLink s).base) = true

def finished (adx : Bool) (s : Cpu) := returned adx true (returned adx false (entered s))

theorem local_frame {adx high : Bool} {base other : Val} {s : Cpu}
    (h : Preconditions adx high base other s) (p : Val)
    (tmp : ¬(block (s.regs.get .rsp)).Contains p)
    (slot : ¬(link s).Contains p)
    (out : ¬(block (result high s)).Contains p) :
    (byteView (returned adx high s).mem).cells p = (byteView s.mem).cells p := by
  obtain ⟨fact, _, _, _, _, _, staged⟩ := phase_effect adx high base other s h
  have prep := prepare_effect high s h.live h.scratch h.input h.separate
  rw [fact.result]
  apply Eq.trans (writeWords_outside _ _ _ 6 p (caller_outside_delta _ h.output p out))
  rw [staged, byteView_write64, prepared, prep.memory]
  apply Eq.trans (write64_cells_outside _ _ _ _ (caller_outside_delta _ h.linkValid p slot))
  exact copied_outside _ _ _ 6 h.scratch p tmp

structure Body (adx : Bool) (s : Cpu) : Prop where
  stack : (finished adx s).regs.get .rsp = temporary s
  live : (finished adx s).ms = none
  value : (readCoefficients (byteView (finished adx s).mem) (output s)).values =
    BlsFp2Neg.reference (readCoefficients (byteView s.mem) (input s)).bytes
  outside : ∀ p, ¬(fieldRegion (output s)).Contains p → ¬(block (temporary s)).Contains p →
    ¬(slot s).Contains p →
    (byteView (finished adx s).mem).cells p = (byteView (pushedMemory s 6)).cells p

theorem scratch_eq (s : Cpu) : slice (stack s) 8 48 = block (temporary s) := by
  simp [stack, slice, block, temporary, BitVec.sub_eq_add_neg, BitVec.add_assoc]

structure Ready (adx : Bool) (s : Cpu) (high : Bool) (u : Cpu) : Prop where
  args : ∃ other, Preconditions adx high s.rip other u
  sp : u.regs.get .rsp = temporary s
  src : u.regs.get .rbp = input s
  dst : u.regs.get .rbx = output s

attribute [local irreducible] entered returned
theorem stages (adx : Bool) (s : Cpu) (b : Boundary adx s) :
    Ready adx s false (entered s) ∧ Ready adx s true (returned adx false (entered s)) ∧
    (finished adx s).rip = s.rip + 229#64 := by
  have e := entry s b.live
  obtain ⟨h, read⟩ := b.toFrame.after_entry (entry_outside s b.live b.stackValid)
  have layout : Layout (byteView (entered s).mem) ((entered s).regs.get .rsp)
      ((entered s).regs.get .rbp) ((entered s).regs.get .rbx) (pool adx s.rip) := by
    rw [e.rsp, e.savedSrc, e.savedDst]; exact h
  have slotEq : link (entered s) = slot s := by
    simp [link, e.rsp, slot, stack, slice, temporary, BitVec.sub_sub]
  have apart (r : Region) (away : (stack s).Disjoint r) : (link (entered s)).Disjoint r := by
    rw [slotEq]
    intro p both
    exact away p ⟨slice_inside _ 0 8 b.stackValid (by change 0+8 ≤ 112; decide) (by decide) p both.1, both.2⟩
  obtain ⟨low, high, _⟩ := body_effect adx (entered s) s.rip e.live e.pc b.target b.back layout
    (by rw [slotEq]; exact slice_valid _ 0 8 b.stackValid (by change 0+8 ≤ 112; decide) (by decide))
    (by rw [e.savedSrc]; exact apart _ b.stackInput)
    (by rw [e.savedDst]; exact apart _ b.stackOutput)
    (by rw [slotEq, e.rsp, ← scratch_eq]; exact slices_disjoint _ 0 8 8 48 b.stackValid
          (by decide) (by change 8+48 ≤ 112; decide) (by decide) (by decide))
    (apart _ b.stackTable)
  obtain ⟨_, _, _, sp, dst, src, _⟩ := phase_effect adx false _ _ _ low
  obtain ⟨_, _, ret, finalSp, _, _, _⟩ := phase_effect adx true _ _ _ high
  refine ⟨⟨⟨_, low⟩, e.rsp, e.savedSrc, e.savedDst⟩,
    ⟨⟨_, high⟩, sp.trans e.rsp, src.trans e.savedSrc, dst.trans e.savedDst⟩, ?_⟩
  exact ret

theorem body (adx : Bool) (s : Cpu) (b : Boundary adx s) : Body adx s := by
  have e := entry s b.live
  obtain ⟨h, read⟩ := b.toFrame.after_entry (entry_outside s b.live b.stackValid)
  have layout : Layout (byteView (entered s).mem) ((entered s).regs.get .rsp)
      ((entered s).regs.get .rbp) ((entered s).regs.get .rbx) (pool adx s.rip) := by
    rw [e.rsp, e.savedSrc, e.savedDst]; exact h
  have slotEq : link (entered s) = slot s := by
    simp [link, e.rsp, slot, stack, slice, temporary, BitVec.sub_sub]
  have apart (r : Region) (away : (stack s).Disjoint r) : (link (entered s)).Disjoint r := by
    rw [slotEq]
    intro p both
    exact away p ⟨slice_inside _ 0 8 b.stackValid (by change 0+8 ≤ 112; decide) (by decide) p both.1, both.2⟩
  obtain ⟨low, high, val⟩ := body_effect adx (entered s) s.rip e.live e.pc b.target b.back layout
    (by rw [slotEq]; exact slice_valid _ 0 8 b.stackValid (by change 0+8 ≤ 112; decide) (by decide))
    (by rw [e.savedSrc]; exact apart _ b.stackInput)
    (by rw [e.savedDst]; exact apart _ b.stackOutput)
    (by rw [slotEq, e.rsp, ← scratch_eq]; exact slices_disjoint _ 0 8 8 48 b.stackValid
          (by decide) (by change 8+48 ≤ 112; decide) (by decide) (by decide))
    (apart _ b.stackTable)
  obtain ⟨_, _, _, sp, dst, _, _⟩ := phase_effect adx false _ _ _ low
  obtain ⟨_, live, _, finalSp, _, _, _⟩ := phase_effect adx true _ _ _ high
  change (readCoefficients (byteView (finished adx s).mem) ((entered s).regs.get .rbx)).values = _ at val
  rw [e.savedDst, e.savedSrc, read] at val
  refine ⟨finalSp.trans (sp.trans e.rsp), live, val, ?_⟩
  intro p out tmp away
  have outside := outside_lane b.output out
  have same : link (returned adx false (entered s)) = link (entered s) := by unfold link; rw [sp]
  rw [← e.mem]
  apply (local_frame high p (by rw [sp, e.rsp]; exact tmp) (by rw [same, slotEq]; exact away)
    (by rw [result, dst, e.savedDst]; exact outside true)).trans
  apply local_frame low p (by rw [e.rsp]; exact tmp) (by rw [slotEq]; exact away)
  simp only [result, e.savedDst, show argOffset false = 0#64 from rfl, BitVec.add_zero]
  exact outside false

end Crypto.BlsFp2NegLegacy.X86_64
