import Proofs.BlsFinalExponentiation.ARMChild

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word Limbs readLimbs conjugated_value)
open Crypto.BlsFp12Mul (values whole element)
open Crypto.BlsFp12Conjugate.ARM64 (Invocation complete sourceAddr targetAddr serial_platform
  prepared_effect ready_callee return_from_callee serial_abi actual_path serial_words serial_outside
  SamePublic public_trace prepared)
open Arm64 (State)

attribute [local irreducible] complete prepared

theorem conjugate_return {base : Word} {l : Layout} {st : Stage}
    (c : Invocation (conjugateBase base))
    (op : st.site.op = .conjugate) (entry : AtCall base l st c.cpu) :
    Returned l st.site c.cpu (complete c.cpu) := by
  have src : sourceAddr c.cpu = st.site.src.address l := entry.first
  have dst : targetAddr c.cpu = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using entry.middle
  have p := prepared_effect c
  have ready := ready_callee c p
  have done := return_from_callee ready
  have fin := serial_abi p ready done
  obtain ⟨v,f,t,r⟩ := serial_platform c.cpu
  refine ⟨fin.pc,fin.stack,fin.live,fin.statusCode,entry.pointers.saved fin.saved,⟨r,v,f,t⟩,?_,?_⟩
  · have value := (congrArg Limbs.values (serial_words p ready done fin)).trans
      (conjugated_value _ c.canonicalInput)
    rw [src, dst] at value
    simp only [Site.expected, op]
    exact value
  · intro addr outside away
    apply serial_outside p ready done fin
    rintro (w | stk)
    · rw [dst] at w
      exact away w
    · exact outside (entry.inside 96 (by decide) addr stk)

private theorem path {base : Word} (c : Invocation base) :
    ∃ a b d, BlsFp12Conjugate.ARM64.Path c a b d := by
  have p := prepared_effect c
  have ready := ready_callee c p
  have done := return_from_callee ready
  exact actual_path c p ready done (serial_abi p ready done)

theorem conjugate_pair {base : Word} {l : Layout} {st : Stage}
    (c d : Invocation (conjugateBase base)) (op : st.site.op = .conjugate)
    (left : AtCall base l st c.cpu) (right : AtCall base l st d.cpu) (sp : c.cpu.sp = d.cpu.sp) :
    Paired base l st.site c.cpu d.cpu := by
  have same : SamePublic c d :=
    ⟨sp,left.first.trans right.first.symm,left.middle.trans right.middle.symm,left.link.trans right.link.symm⟩
  obtain ⟨a,b,e,x⟩ := path c
  obtain ⟨_,_,_,y⟩ := path d
  have run := lift_conjugate (base := base) y.linked
  rw [← public_trace same x y] at run
  refine ⟨_,_,_,?_,lift_conjugate x.linked,run,conjugate_return c op left,conjugate_return d op right⟩
  simp only [List.length_append, List.length_singleton, x.prefixRun.event_count,
    x.calleeRun.event_count, x.suffixRun.event_count, childBudget, op]
  decide +kernel

end Crypto.BlsFinalExponentiation.ARM64
