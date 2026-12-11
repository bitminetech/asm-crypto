import Proofs.BlsFp12Conjugate.X86Invocation
import Proofs.BlsFp12Conjugate.Fp6Memory

namespace Crypto.BlsFp12Conjugate.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.BlsFp6Neg (coefficientRegion readFp2)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_memory frame_saved_outside savedBase)

def prepared (s : Cpu) := execute beforeCall s
def child (s : Cpu) := called s.rip (prepared s)

theorem frame_cells (s : Cpu) (b : Boundary s) (p : Val) (outside : ¬(saved s).Contains p) :
    (byteView (pushedMemory s 6)).cells p = (byteView s.mem).cells p := by
  have valid := slice_valid (stack s) 144 48 b.stackValid (by change 144 + 48 ≤ 192; decide) (by decide)
  have distance := caller_outside_delta _ valid p outside
  rw [show (slice (stack s) 144 48).base = savedBase s from saved_addr s] at distance
  have bytes := frame_saved_outside .entry s p distance
  rw [frame_saved_memory] at bytes
  exact congrArg (fun value => some (none, value)) bytes

theorem prepared_effect_of (s : Cpu) (b : Boundary s) : Prepared s (prepared s) :=
  prepared_effect s b.live b.outputValid b.sourceValid (Or.inr b.separate)

structure CalleeReady (s : Cpu) : Prop where
  target : (Crypto.BlsFp6NegStandard.X86_64.destination (child s)).base = highAddress (output s)
  source : (Crypto.BlsFp6NegStandard.X86_64.left (child s)).base = highAddress (input s)
  stack : Crypto.BlsFp6NegStandard.X86_64.stack (child s) = nestedStack s
  link : Crypto.BlsFp6NegStandard.X86_64.outerLink (child s) = nestedLink s
  modulusRegion : Crypto.BlsFp6NegStandard.X86_64.constants (child s) = constants s
  boundary : Crypto.BlsFp6NegStandard.X86_64.Boundary (child s)
  inputWords : Crypto.BlsFp6Neg.readFp6 (byteView (child s).mem) (highAddress (input s)) =
    Crypto.BlsFp6Neg.readFp6 (byteView s.mem) (highAddress (input s))

theorem child_mem (s : Cpu) (head : Prepared s (prepared s)) :
    byteView (child s).mem =
      (copyWords (byteView (pushedMemory s 6)) (output s) (input s) 36).write64 (nestedLink s).base (resume s.rip) := by
  unfold child called
  rw [byteView_write64, head.memory, head.stack, nested_link_addr, BitVec.sub_sub]
  rfl

theorem child_cells (s : Cpu) (b : Boundary s) (head : Prepared s (prepared s)) (p : Val)
    (outsideStack : ¬(stack s).Contains p) (outsideLow : ¬(low (output s)).Contains p) :
    (byteView (child s).mem).cells p = (byteView s.mem).cells p := by
  have valid := slice_valid (stack s) 128 8 b.stackValid (by change 128 + 8 ≤ 192; decide) (by decide)
  have away : 8 ≤ (p - (nestedLink s).base).toNat :=
    caller_outside_delta _ valid _ (fun inside => outsideStack (nested_link_in_stack s b p inside))
  rw [child_mem s head, write64_cells_outside _ _ _ _ away,
    copied_outside _ _ _ _ (low_valid b.outputValid) _ outsideLow]
  exact frame_cells s b p (fun inside => outsideStack (saved_in_stack s b p inside))

set_option maxRecDepth 11000 in
set_option maxHeartbeats 4000000 in
theorem ready_callee (s : Cpu) (b : Boundary s) (head : Prepared s (prepared s)) :
    CalleeReady s := by
  let c := child s
  have target : (Crypto.BlsFp6NegStandard.X86_64.destination c).base = highAddress (output s) :=
    (called_register s.rip _ .rsi (by decide)).trans head.target
  have source : (Crypto.BlsFp6NegStandard.X86_64.left c).base = highAddress (input s) :=
    (called_register s.rip _ .rdi (by decide)).trans head.source
  have sp : c.regs.get .rsp = (nestedLink s).base := by
    simp only [c, child, called, Regs.get_set_same, head.stack, nested_link_addr, BitVec.sub_sub]
    rfl
  have stk : Crypto.BlsFp6NegStandard.X86_64.stack c = nestedStack s := by
    simp only [Crypto.BlsFp6NegStandard.X86_64.stack, sp, nested_link_addr, nestedStack, stack, slice,
      BitVec.sub_sub, BitVec.add_zero]
    rfl
  have link : Crypto.BlsFp6NegStandard.X86_64.outerLink c = nestedLink s := by
    change Region.mk (c.regs.get .rsp) 8 = _
    rw [sp]
    rfl
  have modRegion : Crypto.BlsFp6NegStandard.X86_64.constants c = constants s := rfl
  have rawWords : readFp6 (byteView c.mem) (highAddress (input s)) = readFp6 (byteView s.mem) (highAddress (input s)) := by
    apply readFp6_agree _ _ _ (high_valid b.sourceValid)
    intro p inside
    apply child_cells s b head p
    · exact fun overlap => b.stackInput p ⟨overlap, held_high b.sourceValid inside⟩
    · exact fun overlap => low_high_separate b.sourceValid (Or.inr b.separate) p ⟨overlap, inside⟩
  have inputWords : Crypto.BlsFp6Neg.readFp6 (byteView c.mem) (highAddress (input s)) =
      Crypto.BlsFp6Neg.readFp6 (byteView s.mem) (highAddress (input s)) := by
    rw [readFp6_common (byteView c.mem), readFp6_common (byteView s.mem)]
    exact rawWords
  have dstEq : Crypto.BlsFp6NegStandard.X86_64.destination c = high (output s) := by
    change Region.mk (output c) 288 = Region.mk (highAddress (output s)) 288
    exact congrArg (fun base => Region.mk base 288) target
  have srcEq : Crypto.BlsFp6NegStandard.X86_64.left c = high (input s) := by
    change Region.mk (input c) 288 = Region.mk (highAddress (input s)) 288
    exact congrArg (fun base => Region.mk base 288) source
  have modulo : readWords (byteView c.mem) (constants s).base = modulusWords := by
    rw [← b.modulus]
    apply words_agree _ _ b.constantsValid
    intro p inside
    exact child_cells s b head p (fun overlap => b.stackConstants p ⟨overlap, inside⟩)
      (fun overlap => b.outputConstants p ⟨held_low overlap, inside⟩)
  have linkWord : c.mem.readSize .q (Crypto.BlsFp6NegStandard.X86_64.outerLink c).base = resume s.rip :=
    called_return s.rip (prepared s)
  refine ⟨target, source, stk, link, modRegion, ?_, inputWords⟩
  constructor
  · exact head.live
  · exact b.childTargets (.outer 0)
  · exact b.childTargets (.inner false)
  · exact b.childLinks (.inner false)
  · exact b.childLinks (.inner true)
  · intro lane
    exact b.childLinks (.outer lane)
  · rw [linkWord]
    exact b.resumeCanonical
  · rw [dstEq]; exact high_valid b.outputValid
  · rw [srcEq]; exact high_valid b.sourceValid
  · rw [stk]; exact slice_valid _ 0 128 b.stackValid (by change 0 + 128 ≤ 192; decide) (by decide)
  · rw [modRegion]; exact b.constantsValid
  · rw [link]; exact slice_valid _ 128 8 b.stackValid (by change 128 + 8 ≤ 192; decide) (by decide)
  · rw [stk, srcEq]
    exact fun p both => b.stackInput p ⟨nested_stack_in_stack s b p both.1, held_high b.sourceValid both.2⟩
  · rw [stk, dstEq]
    exact fun p both => b.stackOutput p ⟨nested_stack_in_stack s b p both.1, held_high b.outputValid both.2⟩
  · rw [stk, modRegion]
    exact fun p both => b.stackConstants p ⟨nested_stack_in_stack s b p both.1, both.2⟩
  · rw [stk, link]
    exact slices_disjoint (stack s) 0 128 128 8 b.stackValid
      (by decide) (by change 128 + 8 ≤ 192; decide) (by decide) (by decide)
  · rw [dstEq, modRegion]
    exact fun p both => b.outputConstants p ⟨held_high b.outputValid both.1, both.2⟩
  · rw [dstEq, link]
    exact fun p both => b.stackOutput p ⟨nested_link_in_stack s b p both.2, held_high b.outputValid both.1⟩
  · rw [dstEq, srcEq]
    exact fun addr hit => b.separate addr ⟨held_high b.outputValid hit.1, held_high b.sourceValid hit.2⟩
  · intro i
    have canonical : (Crypto.BlsFp6Neg.readFp6 (byteView c.mem) (highAddress (input s))).canonical := by
      rw [inputWords]
      exact b.canonicalInput.2
    change (readFp2 (byteView c.mem) (coefficientRegion (Crypto.BlsFp6NegStandard.X86_64.left c).base i).base).canonical
    rw [source]
    obtain ⟨first, second, third⟩ := canonical
    fin_cases i
    · exact first
    · exact second
    · exact third
  · rw [modRegion]; exact modulo

end Crypto.BlsFp12Conjugate.X86_64
