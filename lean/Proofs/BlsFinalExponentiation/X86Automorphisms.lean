import Proofs.BlsFinalExponentiation.X86Child

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsFp12Mul (values whole element)
variable [FeatureProfile]
set_option maxRecDepth 18000

theorem frobenius_return {base : Val} {x : Cpu} {l : Layout} {st : Stage}
    {c : BlsFp12Frobenius.X86_64.Invocation base} {out : Cpu}
    (op : st.site.op = .frobenius) (entry : AtCall x l st c.cpu)
    (h : BlsFp12Frobenius.X86_64.Return c.cpu out) : Returned l st.site c.cpu out := by
  have src : c.cpu.regs.get .rdi = st.site.src.address l := entry.first
  have dst : c.cpu.regs.get .rsi = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using entry.middle
  refine ⟨h.pc, h.stack, h.live, h.status, h.saved, ?_, ?_⟩
  · have value := h.value
    change values (byteView out.mem) (c.cpu.regs.get .rsi) =
      BlsFp12Frobenius.reference (element (byteView c.cpu.mem) (c.cpu.regs.get .rdi)) at value
    rw [dst, src] at value
    simpa only [Site.expected, op] using value
  · intro p outside away
    apply h.frame
    · exact fun hit => outside (entry.inside 472 (by decide) p hit)
    · change ¬(whole (c.cpu.regs.get .rsi)).Contains p
      rw [dst]
      exact away

theorem frobenius_pair {base : Val} {x y : Cpu} {a b : Authority} {l : Layout} {st : Stage}
    (c d : BlsFp12Frobenius.X86_64.Invocation base) (op : st.site.op = .frobenius)
    (left : AtCall x l st c.cpu) (right : AtCall y l st d.cpu) (sp : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (pc : x.rip = y.rip) (ga : Subset c.authority a) (gb : Subset d.authority b) :
    Paired x y a b l st.site c.cpu d.cpu := by
  have same : BlsFp12Frobenius.X86_64.SamePublic c.cpu d.cpu :=
    ⟨left.first.trans right.first.symm, left.middle.trans right.middle.symm,
      sp, left.link.trans (by rw [pc]; exact right.link.symm)⟩
  obtain ⟨s,events,one,h,ts⟩ := BlsFp12Frobenius.X86_64.linked_return c
  obtain ⟨t,f,two,j,tt⟩ := BlsFp12Frobenius.X86_64.linked_return d
  have eq := BlsFp12Frobenius.X86_64.transcript_public c d same ts tt
  subst f
  have count := (BlsFp12Frobenius.X86_64.transcript_length ts).le
  refine ⟨s,t,events, by simpa only [childBudget, op] using count,

    ?_, ?_, frobenius_return (c := c) op left h,frobenius_return (c := d) op right j⟩
  · rw [← List.append_nil events]
    exact .frobenius (child := c.cpu) (by rw [left.pc, callee, op, Op.x86Delta]; cases hasADX <;> rfl) ga (by rw [c.pc]; exact one) (.nil _)
  · rw [← List.append_nil events]
    exact .frobenius (child := d.cpu) (by rw [right.pc, callee, op, Op.x86Delta]; cases hasADX <;> rfl) gb (by rw [d.pc]; exact two) (.nil _)

theorem power_return {base : Val} {x : Cpu} {l : Layout} {st : Stage} {e : Exponent}
    {c : BlsFp12CyclotomicPow.X86_64.Invocation base} {out : Cpu}
    (op : st.site.op = .power e) (entry : AtCall x l st c.cpu)
    (word : BlsFp12CyclotomicPow.X86_64.exponent c.cpu = BitVec.ofNat 64 e.value)
    (h : BlsFp12CyclotomicPow.X86_64.NativeResult c out) : Returned l st.site c.cpu out := by
  have src : c.cpu.regs.get .rdi = st.site.src.address l := entry.first
  have dst : c.cpu.regs.get .rdx = st.site.dst.address l :=
    entry.last _ (by simp only [Site.arg2, op])
  refine ⟨h.returns, h.stackPointer, h.live, h.status, h.saved, ?_, ?_⟩
  · have value := h.value
    change values (byteView out.mem) (c.cpu.regs.get .rdx) =
      BlsFp12CyclotomicPow.reference (element (byteView c.cpu.mem) (c.cpu.regs.get .rdi)) (BlsFp12CyclotomicPow.X86_64.exponent c.cpu) at value
    rw [dst, src, word] at value
    simpa only [Site.expected, op] using value
  · intro p outside away
    apply congrArg some
    apply congrArg (Prod.mk _)
    apply h.frame
    · exact fun hit => outside (entry.inside 3560 (by decide) p hit)
    · change ¬(whole (c.cpu.regs.get .rdx)).Contains p
      rw [dst]
      exact away

theorem power_pair {base : Val} {x y : Cpu} {a b : Authority} {l : Layout} {st : Stage} {e : Exponent}
    (c d : BlsFp12CyclotomicPow.X86_64.Invocation base) (op : st.site.op = .power e)
    (left : AtCall x l st c.cpu) (right : AtCall y l st d.cpu) (sp : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (pc : x.rip = y.rip) (ga : Subset c.authority a) (gb : Subset d.authority b)
    (u : BlsFp12CyclotomicPow.X86_64.exponent c.cpu = BitVec.ofNat 64 e.value)
    (v : BlsFp12CyclotomicPow.X86_64.exponent d.cpu = BitVec.ofNat 64 e.value) :
    Paired x y a b l st.site c.cpu d.cpu := by
  have same : BlsFp12CyclotomicPow.X86_64.SamePublic c.cpu d.cpu :=
    ⟨c.pc.trans d.pc.symm, sp,
      (left.last (.data st.site.dst) (by simp [Site.arg2, op])).trans
        (right.last _ (by simp [Site.arg2, op])).symm,
      left.first.trans right.first.symm, left.middle.trans right.middle.symm, u.trans v.symm, left.link.trans (by rw [pc]; exact right.link.symm)⟩
  obtain ⟨s,t,events,one,two,a,b,count⟩ := BlsFp12CyclotomicPow.X86_64.paired c d same
  refine ⟨s,t,events, by simpa only [childBudget, op] using count,

    ?_, ?_, power_return op left u a,power_return op right v b⟩
  · rw [← List.append_nil events]
    exact .power (by rw [left.pc, callee, op, Op.x86Delta]; cases hasADX <;> rfl) ga one (.nil _)
  · rw [← List.append_nil events]
    exact .power (by rw [right.pc, callee, op, Op.x86Delta]; cases hasADX <;> rfl) gb two (.nil _)

end Crypto.BlsFinalExponentiation.X86_64
