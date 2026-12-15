import Proofs.BlsFinalExponentiation.RISCVChild

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsFp12Mul (values whole element)
set_option maxRecDepth 18000

theorem inverse_return {base : Addr} {x : CPU} {l : Layout} {st : Stage}
    {c : BlsFp12Inverse.RISCV64.Invocation base} {out : CPU}
    (op : st.site.op = .inverse) (entry : AtCall x l st c.cpu)
    (h : BlsFp12Inverse.RISCV64.SerialResult c out) : Returned l st.site c.cpu out := by
  have src : c.cpu.reg 10#5 = st.site.src.address l := entry.first
  have dst : c.cpu.reg 11#5 = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using entry.middle
  refine ⟨h.returns, h.stack, h.status, entry.pointers.kept h.regs, platform_kept h.regs, ?_, ?_⟩
  · have value := h.value
    change values out.mem (c.cpu.reg 11#5) =
      BlsFp12Inverse.reference (element c.cpu.mem (c.cpu.reg 10#5)) at value
    rw [dst, src] at value
    simpa only [Site.expected, op] using value
  · intro p outside away
    apply h.frame
    · exact fun hit => outside (entry.inside 2528 (by decide) p hit)
    · change ¬(whole (c.cpu.reg 11#5)).Contains p
      rw [dst]
      exact away

theorem inverse_pair {base : Addr} {x y : CPU} {l : Layout} {st : Stage}
    (c d : BlsFp12Inverse.RISCV64.Invocation base) (op : st.site.op = .inverse)
    (left : AtCall x l st c.cpu) (right : AtCall y l st d.cpu) (sp : c.cpu.reg 2#5 = d.cpu.reg 2#5)
    (pc : x.pc = y.pc) :
    Paired x y c.ambient d.ambient l st.site c.cpu d.cpu := by
  have same : BlsFp12Inverse.RISCV64.Public c.cpu d.cpu :=
    ⟨left.first.trans right.first.symm, left.middle.trans right.middle.symm,
      sp, left.link.trans (by rw [pc]; exact right.link.symm)⟩
  obtain ⟨s,t,events,count,one,two,a,b⟩ := BlsFp12Inverse.RISCV64.paired c d same
  exact ⟨s,t,nativeEvents events, by simpa only [nativeEvents,List.length_map,childBudget, op] using count,
    .inverse (by rw [left.pc,op]; rfl) rfl one,
    .inverse (by rw [right.pc,op]; rfl) rfl two,
    inverse_return op left a,inverse_return op right b⟩

theorem multiply_return {base : Addr} {x : CPU} {l : Layout} {st : Stage} {r : Slot}
    {c : BlsFp12MulStandard.RISCV64.Invocation base} {out : CPU}
    (op : st.site.op = .multiply r) (entry : AtCall x l st c.cpu)
    (h : BlsFp12MulStandard.RISCV64.SerialResult c out) : Returned l st.site c.cpu out := by
  have src : c.cpu.reg 10#5 = st.site.src.address l := entry.first
  have arg : c.cpu.reg 11#5 = r.address l := by
    simpa only [Site.arg1, op, Slot.address] using entry.middle
  have dst : c.cpu.reg 12#5 = st.site.dst.address l :=
    entry.last _ (by simp only [Site.arg2, op])
  refine ⟨h.returns, h.stack, h.status, entry.pointers.kept h.regs, platform_kept h.regs, ?_, ?_⟩
  · have value := h.value
    change values out.mem (c.cpu.reg 12#5) =
      BlsFp12Mul.reference (element c.cpu.mem (c.cpu.reg 10#5)) (element c.cpu.mem (c.cpu.reg 11#5)) at value
    rw [dst, src, arg] at value
    simpa only [Site.expected, op] using value
  · intro p outside away
    apply h.frame
    · exact fun hit => outside (entry.inside 3104 (by decide) p hit)
    · change ¬(whole (c.cpu.reg 12#5)).Contains p
      rw [dst]
      exact away

theorem multiply_pair {base : Addr} {x y : CPU} {l : Layout} {st : Stage} {r : Slot}
    (c d : BlsFp12MulStandard.RISCV64.Invocation base) (op : st.site.op = .multiply r)
    (left : AtCall x l st c.cpu) (right : AtCall y l st d.cpu) (sp : c.cpu.reg 2#5 = d.cpu.reg 2#5)
    (pc : x.pc = y.pc) :
    Paired x y c.ambient d.ambient l st.site c.cpu d.cpu := by
  have same : BlsFp12MulStandard.RISCV64.Public c.cpu d.cpu :=
    ⟨left.first.trans right.first.symm, left.middle.trans right.middle.symm,
      (left.last (.data st.site.dst) (by simp [Site.arg2, op])).trans
        (right.last _ (by simp [Site.arg2, op])).symm,
      sp, left.link.trans (by rw [pc]; exact right.link.symm)⟩
  obtain ⟨s,t,events,count,one,two,a,b⟩ := BlsFp12MulStandard.RISCV64.paired c d same
  exact ⟨s,t,nativeEvents events, by simpa only [nativeEvents,List.length_map,childBudget, op] using count,
    .multiply (by rw [left.pc,op]; rfl) rfl one,
    .multiply (by rw [right.pc,op]; rfl) rfl two,
    multiply_return op left a,multiply_return op right b⟩

end Crypto.BlsFinalExponentiation.RISCV64
