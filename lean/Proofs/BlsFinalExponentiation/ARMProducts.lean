import Proofs.BlsFinalExponentiation.ARMChild

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul (values whole element)
open Arm64 (State)

theorem inverse_return {base : Word} {l : Layout} {st : Stage}
    {c : BlsFp12Inverse.ARM64.Invocation (inverseBase base)} {out : State}
    (op : st.site.op = .inverse) (entry : AtCall base l st c.cpu)
    (h : BlsFp12Inverse.ARM64.SerialResult c out) : Returned l st.site c.cpu out := by
  have src : c.cpu.readReg64 .x0 = st.site.src.address l := entry.first
  have dst : c.cpu.readReg64 .x1 = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using entry.middle
  refine ⟨h.returns, h.abi.stack, h.live, h.status, entry.pointers.abi h.abi, abi_platform h.abi, ?_, ?_⟩
  · have value := h.value
    change values out.mem (c.cpu.readReg64 .x1) =
      BlsFp12Inverse.reference (element c.cpu.mem (c.cpu.readReg64 .x0)) at value
    rw [dst, src] at value
    simpa only [Site.expected, op] using value
  · intro p outside away
    apply h.outside
    · change ¬(whole (c.cpu.readReg64 .x1)).Contains p
      rw [dst]
      exact away
    · exact fun hit => outside (entry.inside 2416 (by decide) p hit)

theorem inverse_pair {base : Word} {l : Layout} {st : Stage}
    (c d : BlsFp12Inverse.ARM64.Invocation (inverseBase base)) (op : st.site.op = .inverse)
    (left : AtCall base l st c.cpu) (right : AtCall base l st d.cpu) (sp : c.cpu.sp = d.cpu.sp) :
    Paired base l st.site c.cpu d.cpu := by
  have same : BlsFp12Inverse.ARM64.SamePublic c.cpu d.cpu :=
    ⟨sp, left.first.trans right.first.symm, left.middle.trans right.middle.symm,
      left.link.trans right.link.symm⟩
  obtain ⟨s,t,events,count,one,two,a,b⟩ := BlsFp12Inverse.ARM64.paired c d same
  exact ⟨s,t,events, by simpa only [childBudget, op] using count,
    lift_inverse one,lift_inverse two,inverse_return op left a,inverse_return op right b⟩

theorem multiply_return {base : Word} {l : Layout} {st : Stage} {r : Slot}
    {c : BlsFp12MulStandard.ARM64.Invocation (multiplyBase base)} {out : State}
    (op : st.site.op = .multiply r) (entry : AtCall base l st c.cpu)
    (h : BlsFp12MulStandard.ARM64.SerialResult c out) : Returned l st.site c.cpu out := by
  have src : c.cpu.readReg64 .x0 = st.site.src.address l := entry.first
  have arg : c.cpu.readReg64 .x1 = r.address l := by
    simpa only [Site.arg1, op, Slot.address] using entry.middle
  have dst : c.cpu.readReg64 .x2 = st.site.dst.address l :=
    entry.last _ (by simp only [Site.arg2, op])
  refine ⟨h.returns, h.abi.stack, h.live, h.status, entry.pointers.abi h.abi, abi_platform h.abi, ?_, ?_⟩
  · have value := h.value
    change values out.mem (c.cpu.readReg64 .x2) =
      BlsFp12Mul.reference (element c.cpu.mem (c.cpu.readReg64 .x0)) (element c.cpu.mem (c.cpu.readReg64 .x1)) at value
    rw [dst, src, arg] at value
    simpa only [Site.expected, op] using value
  · intro p outside away
    apply h.outside
    · change ¬(whole (c.cpu.readReg64 .x2)).Contains p
      rw [dst]
      exact away
    · exact fun hit => outside (entry.inside 2992 (by decide) p hit)

theorem multiply_pair {base : Word} {l : Layout} {st : Stage} {r : Slot}
    (c d : BlsFp12MulStandard.ARM64.Invocation (multiplyBase base)) (op : st.site.op = .multiply r)
    (left : AtCall base l st c.cpu) (right : AtCall base l st d.cpu) (sp : c.cpu.sp = d.cpu.sp) :
    Paired base l st.site c.cpu d.cpu := by
  have same : BlsFp12MulStandard.ARM64.SamePublic c.cpu d.cpu :=
    ⟨sp, left.first.trans right.first.symm, left.middle.trans right.middle.symm,
      (left.last (.data st.site.dst) (by simp [Site.arg2, op])).trans
        (right.last _ (by simp [Site.arg2, op])).symm,
      left.link.trans right.link.symm⟩
  obtain ⟨s,t,events,count,one,two,a,b⟩ := BlsFp12MulStandard.ARM64.paired c d same
  exact ⟨s,t,events, by simpa only [childBudget, op] using count,
    lift_multiply one,lift_multiply two,multiply_return op left a,multiply_return op right b⟩

end Crypto.BlsFinalExponentiation.ARM64
