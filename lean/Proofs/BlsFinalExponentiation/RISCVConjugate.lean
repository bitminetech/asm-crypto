import Proofs.BlsFinalExponentiation.RISCVChild

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsFp12Mul (values whole element)

open Crypto.BlsFp12Conjugate (Limbs conjugated_value)
open Crypto.BlsFp12Conjugate.RISCV64 (scopeAt input output AmbientInvocation)

theorem conjugate_return {base : Addr} {x : CPU} {l : Layout} {st : Stage}
    {c : AmbientInvocation base} {t : CPU}
    (op : st.site.op = .conjugate) (entry : AtCall x l st c.cpu)
    (h : BlsFp12Conjugate.RISCV64.Result c t)
    (frame : ∀ p, ¬(scopeAt c.cpu).exclusive p → t.mem.cells p = c.cpu.mem.cells p) :
    Returned l st.site c.cpu t := by
  have src : input c.cpu = st.site.src.address l := entry.first
  have dst : output c.cpu = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using entry.middle
  refine ⟨h.returns,h.stack,h.statusCode,entry.pointers.saved h.saved,?_,?_,?_⟩
  · rintro r (rfl|rfl) <;> exact h.fixed _ (by decide)
  · have v := (congrArg Limbs.values h.exactWords).trans
      (conjugated_value _ c.boundary.canonicalInput)
    rw [src,dst] at v
    simp only [Site.expected,op]
    exact v
  · intro p outside away
    apply frame
    rintro (w|hit)
    · change (whole (output c.cpu)).Contains p at w
      rw [dst] at w
      exact away w
    · exact outside (entry.inside 336 (by decide) p hit)

theorem conjugate_pair {base : Addr} {x y : CPU} {l : Layout} {st : Stage} {a b : BorrowScope}
    (c d : AmbientInvocation base) (op : st.site.op = .conjugate)
    (left : AtCall x l st c.cpu) (right : AtCall y l st d.cpu) (sp : c.cpu.reg 2#5 = d.cpu.reg 2#5)
    (pc : x.pc = y.pc) :
    Paired x y a b l st.site c.cpu d.cpu := by
  have same : BlsFp12Conjugate.RISCV64.SamePublic c.cpu d.cpu :=
    ⟨c.pc.trans d.pc.symm,sp,left.link.trans (by rw [pc]; exact right.link.symm),
      left.middle.trans right.middle.symm,left.first.trans right.first.symm⟩
  obtain ⟨s,t,events,count,one,two,h,k,f,g⟩ := BlsFp12Conjugate.RISCV64.serial_pair c d same
  exact ⟨s,t,nativeEvents events,by simp only [nativeEvents,List.length_map,childBudget,op,count,le_refl],
    .conjugate (by rw [left.pc,op]; rfl) c.placed one,
    .conjugate (by rw [right.pc,op]; rfl) d.placed two,
    conjugate_return op left h f,conjugate_return op right k g⟩

end Crypto.BlsFinalExponentiation.RISCV64
