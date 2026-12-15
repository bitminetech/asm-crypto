import Proofs.BlsFinalExponentiation.ARMChild

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul (values whole element)
open Crypto.BlsFp12CyclotomicPow.ARM64 (PlatformFrame)
open Arm64 (State)

theorem frobenius_return {base : Word} {l : Layout} {st : Stage} {s t : State}
    {events : List InstructionObservation}
    (op : st.site.op = .frobenius) (entry : AtCall base l st s)
    (path : BlsFp12Frobenius.ARM64.LinkedExecution (frobeniusBase base) s events t)
    (h : BlsFp12Frobenius.ARM64.Return s t) : Returned l st.site s t := by
  have src : BlsFp12Frobenius.ARM64.input s = st.site.src.address l := entry.first
  have dst : BlsFp12Frobenius.ARM64.output s = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using entry.middle
  have frame := path.platform_frame
  refine ⟨h.pc,h.stack,h.live,h.zero,entry.pointers.saved h.restored,
    ⟨frame.regs 18#5 (by decide),frame.vectors,frame.fpsr,frame.threadPointer⟩, ?_, ?_⟩
  · simpa only [Site.expected, op, src, dst] using h.value
  · intro p outside away
    apply h.frame p (fun hit => outside (entry.inside 576 (by decide) p hit))
    rw [dst]
    exact away

theorem frobenius_pair {base : Word} {l : Layout} {st : Stage}
    (c d : BlsFp12Frobenius.ARM64.Invocation (frobeniusBase base)) (op : st.site.op = .frobenius)
    (left : AtCall base l st c.cpu) (right : AtCall base l st d.cpu) (sp : c.cpu.sp = d.cpu.sp)
    (aligned : (frobeniusBase base).toNat % 4 = 0) :
    Paired base l st.site c.cpu d.cpu := by
  have same : BlsFp12Frobenius.ARM64.SamePublic c.cpu d.cpu :=
    ⟨sp,left.first.trans right.first.symm,left.middle.trans right.middle.symm,left.link.trans right.link.symm⟩
  obtain ⟨s,a,one,h,count,ts⟩ := BlsFp12Frobenius.ARM64.linked_return c aligned
  obtain ⟨t,b,two,k,_,tt⟩ := BlsFp12Frobenius.ARM64.linked_return d aligned
  have eq := BlsFp12Frobenius.ARM64.transcript_public c d same ts tt
  subst b
  exact ⟨s,t,a,by simp only [childBudget, op, count, le_refl], lift_frobenius one, lift_frobenius two,
    frobenius_return op left one h,frobenius_return op right two k⟩

theorem power_return {base : Word} {l : Layout} {st : Stage} {e : Exponent}
    {c : BlsFp12CyclotomicPow.ARM64.Invocation (powerBase base)} {t : State}
    (op : st.site.op = .power e) (entry : AtCall base l st c.cpu)
    (word : BlsFp12CyclotomicPow.ARM64.exponent c.cpu = BitVec.ofNat 64 e.value)
    (h : BlsFp12CyclotomicPow.ARM64.NativeResult c t) : Returned l st.site c.cpu t := by
  have src : (BlsFp12CyclotomicPow.ARM64.baseRegion c.cpu).base = st.site.src.address l := entry.first
  have dst : (BlsFp12CyclotomicPow.ARM64.resultRegion c.cpu).base = st.site.dst.address l :=
    entry.last (.data st.site.dst) (by simp [Site.arg2, op])
  refine ⟨h.pc,h.sp,h.live,h.status,entry.pointers.saved h.saved,h.platform,?_,?_⟩
  · simpa only [Site.expected, op, src, dst, word] using h.value
  · intro p outside away
    apply h.frame
    rintro (target | stack)
    · apply away
      change (whole (BlsFp12CyclotomicPow.ARM64.resultRegion c.cpu).base).Contains p at target
      rwa [dst] at target
    · exact outside (entry.inside 3664 (by decide) p stack)

theorem power_pair {base : Word} {l : Layout} {st : Stage} {e : Exponent}
    (c d : BlsFp12CyclotomicPow.ARM64.Invocation (powerBase base)) (op : st.site.op = .power e)
    (left : AtCall base l st c.cpu) (right : AtCall base l st d.cpu) (sp : c.cpu.sp = d.cpu.sp)
    (x : BlsFp12CyclotomicPow.ARM64.exponent c.cpu = BitVec.ofNat 64 e.value)
    (y : BlsFp12CyclotomicPow.ARM64.exponent d.cpu = BitVec.ofNat 64 e.value) :
    Paired base l st.site c.cpu d.cpu := by
  have same : BlsFp12CyclotomicPow.ARM64.SamePublic c.cpu d.cpu :=
    ⟨c.pc.trans d.pc.symm,
      (left.last (.data st.site.dst) (by simp [Site.arg2, op])).trans
        (right.last _ (by simp [Site.arg2, op])).symm,
      left.first.trans right.first.symm,left.middle.trans right.middle.symm,
      x.trans y.symm,sp,left.link.trans right.link.symm⟩
  obtain ⟨s,a,one,h,ts⟩ := BlsFp12CyclotomicPow.ARM64.serial c
  obtain ⟨t,b,two,k,tt⟩ := BlsFp12CyclotomicPow.ARM64.serial d
  have eq := ts.public_trace same tt
  subst b
  exact ⟨s,t,a,by simpa only [childBudget, op] using ts.bounded, lift_power one, lift_power two,
    power_return op left x h,power_return op right y k⟩

end Crypto.BlsFinalExponentiation.ARM64
