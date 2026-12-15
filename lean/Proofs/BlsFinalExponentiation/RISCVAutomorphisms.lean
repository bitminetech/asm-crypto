import Proofs.BlsFinalExponentiation.RISCVChild

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.BlsFp12Mul (values whole element)

theorem frobenius_return {x : CPU} {l : Layout} {st : Stage} {s t : CPU}
    (op : st.site.op = .frobenius) (entry : AtCall x l st s)
    (h : BlsFp12Frobenius.RISCV64.Return s t) : Returned l st.site s t := by
  have src : BlsFp12Frobenius.RISCV64.input s = st.site.src.address l := entry.first
  have dst : BlsFp12Frobenius.RISCV64.output s = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using entry.middle
  refine ⟨h.pc,h.sp,h.status,entry.pointers.saved h.saved,h.platform,?_,?_⟩
  · have v := h.value
    rw [src,dst] at v
    simpa only [Site.expected,op] using v
  · intro p outside away
    apply h.frame
    · exact fun hit => outside (entry.inside 512 (by decide) p hit)
    · rw [dst]; exact away

theorem frobenius_pair {base : Addr} {x y : CPU} {l : Layout} {st : Stage} {a b : BorrowScope}
    (c d : BlsFp12Frobenius.RISCV64.Ambient.Call base) (op : st.site.op = .frobenius)
    (left : AtCall x l st c.cpu) (right : AtCall y l st d.cpu) (sp : c.cpu.reg 2#5 = d.cpu.reg 2#5)
    (pc : x.pc = y.pc) :
    Paired x y a b l st.site c.cpu d.cpu := by
  have same : BlsFp12Frobenius.RISCV64.SamePublic c.cpu d.cpu :=
    ⟨sp,left.first.trans right.first.symm,left.middle.trans right.middle.symm,
      left.link.trans (by rw [pc]; exact right.link.symm)⟩
  obtain ⟨s,t,events,count,one,two,h,k⟩ := BlsFp12Frobenius.RISCV64.Ambient.serial_pair c d same
  refine ⟨s,t,events,by simp only [childBudget,op,count,le_refl],?_,?_,
    frobenius_return op left h,frobenius_return op right k⟩
  · have eq : (frobeniusAnchor x).pc = base := by rw [← c.pc,left.pc,op]; rfl
    apply Path.frobenius <;> rw [eq]
    · exact c.images
    · exact one
  · have eq : (frobeniusAnchor y).pc = base := by rw [← d.pc,right.pc,op]; rfl
    apply Path.frobenius <;> rw [eq]
    · exact d.images
    · exact two

open Crypto.BlsFp12CyclotomicPow.RISCV64 (baseRegion resultRegion exponent parameters)

theorem power_return {base : Addr} {x : CPU} {l : Layout} {st : Stage} {e : Exponent}
    {c : BlsFp12CyclotomicPow.RISCV64.Ambient.Call base} {t : CPU}
    (op : st.site.op = .power e) (entry : AtCall x l st c.cpu)
    (word : exponent c.cpu = BitVec.ofNat 64 e.value)
    (h : BlsFp12CyclotomicPow.RISCV64.Ambient.Result c t)
    (frame : ∀ p, ¬(parameters c.cpu).exclusive p → t.mem.cells p = c.cpu.mem.cells p) :
    Returned l st.site c.cpu t := by
  have src : (baseRegion c.cpu).base = st.site.src.address l := entry.first
  have dst : (resultRegion c.cpu).base = st.site.dst.address l :=
    entry.last (.data st.site.dst) (by simp [Site.arg2, op])
  refine ⟨h.pc,h.sp,h.status,entry.pointers.saved h.saved,?_,?_,?_⟩
  · rintro r (rfl|rfl)
    · exact h.platform.1
    · exact h.platform.2
  · have v := h.value
    rw [src,dst,word] at v
    simpa only [Site.expected,op] using v
  · intro p outside away
    apply frame
    rintro (w|hit)
    · change (whole (resultRegion c.cpu).base).Contains p at w
      rw [dst] at w
      exact away w
    · exact outside (entry.inside 3728 (by decide) p hit)

theorem power_pair {base : Addr} {x y : CPU} {l : Layout} {st : Stage} {a b : BorrowScope} {e : Exponent}
    (c d : BlsFp12CyclotomicPow.RISCV64.Ambient.Call base) (op : st.site.op = .power e)
    (left : AtCall x l st c.cpu) (right : AtCall y l st d.cpu) (sp : c.cpu.reg 2#5 = d.cpu.reg 2#5)
    (pc : x.pc = y.pc)
    (u : exponent c.cpu = BitVec.ofNat 64 e.value) (v : exponent d.cpu = BitVec.ofNat 64 e.value) :
    Paired x y a b l st.site c.cpu d.cpu := by
  have same : BlsFp12CyclotomicPow.RISCV64.SamePublic c.cpu d.cpu :=
    ⟨c.pc.trans d.pc.symm,sp,left.link.trans (by rw [pc]; exact right.link.symm),
      (left.last (.data st.site.dst) (by simp [Site.arg2, op])).trans
        (right.last _ (by simp [Site.arg2, op])).symm,
      left.first.trans right.first.symm,left.middle.trans right.middle.symm,u.trans v.symm⟩
  obtain ⟨s,t,events,count,one,two,h,k,f,g⟩ := BlsFp12CyclotomicPow.RISCV64.Ambient.serial_pair c d same
  exact ⟨s,t,nativeEvents events,by simpa only [nativeEvents,List.length_map,childBudget,op] using count,
    .power (by rw [left.pc,op]; rfl) one, .power (by rw [right.pc,op]; rfl) two,
    power_return op left u h f,power_return op right v k g⟩

end Crypto.BlsFinalExponentiation.RISCV64
