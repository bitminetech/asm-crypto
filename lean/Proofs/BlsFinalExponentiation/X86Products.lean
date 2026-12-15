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

theorem inverse_return {base : Val} {x : Cpu} {l : Layout} {st : Stage}
    {c : BlsFp12Inverse.X86_64.Invocation base} {out : Cpu}
    (op : st.site.op = .inverse) (entry : AtCall x l st c.cpu)
    (h : BlsFp12Inverse.X86_64.SerialResult c out) : Returned l st.site c.cpu out := by
  have src : c.cpu.regs.get .rdi = st.site.src.address l := entry.first
  have dst : c.cpu.regs.get .rsi = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using entry.middle
  refine ⟨h.returns, h.stack, h.live, h.status, h.saved, ?_, ?_⟩
  · have value := h.value
    change values (byteView out.mem) (c.cpu.regs.get .rsi) =
      BlsFp12Inverse.reference (element (byteView c.cpu.mem) (c.cpu.regs.get .rdi)) at value
    rw [dst, src] at value
    simpa only [Site.expected, op] using value
  · intro p outside away
    apply congrArg some
    apply congrArg (Prod.mk _)
    apply h.frame
    · exact fun hit => outside (entry.inside 2344 (by decide) p hit)
    · change ¬(whole (c.cpu.regs.get .rsi)).Contains p
      rw [dst]
      exact away

theorem inverse_pair {base : Val} {x y : Cpu} {a b : Authority} {l : Layout} {st : Stage}
    (c d : BlsFp12Inverse.X86_64.Invocation base) (op : st.site.op = .inverse)
    (left : AtCall x l st c.cpu) (right : AtCall y l st d.cpu) (sp : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (pc : x.rip = y.rip) (ga : Subset c.authority a) (gb : Subset d.authority b) :
    Paired x y a b l st.site c.cpu d.cpu := by
  have same : BlsFp12Inverse.X86_64.Public c.cpu d.cpu :=
    ⟨left.first.trans right.first.symm, left.middle.trans right.middle.symm,
      sp, left.link.trans (by rw [pc]; exact right.link.symm)⟩
  obtain ⟨s,t,events,count,one,two,a,b⟩ := BlsFp12Inverse.X86_64.paired c d same
  refine ⟨s,t,events, by simpa only [childBudget, op] using count,

    ?_, ?_, inverse_return op left a,inverse_return op right b⟩
  · rw [← List.append_nil events]
    exact .inverse (by rw [left.pc, callee, op, Op.x86Delta]; cases hasADX <;> rfl) ga one (.nil _)
  · rw [← List.append_nil events]
    exact .inverse (by rw [right.pc, callee, op, Op.x86Delta]; cases hasADX <;> rfl) gb two (.nil _)

theorem multiply_return {base : Val} {x : Cpu} {l : Layout} {st : Stage} {r : Slot}
    {c : BlsFp12MulStandard.X86_64.Invocation base} {out : Cpu}
    (op : st.site.op = .multiply r) (entry : AtCall x l st c.cpu)
    (h : BlsFp12MulStandard.X86_64.SerialResult c out) : Returned l st.site c.cpu out := by
  have src : c.cpu.regs.get .rdi = st.site.src.address l := entry.first
  have arg : c.cpu.regs.get .rsi = r.address l := by
    simpa only [Site.arg1, op, Slot.address] using entry.middle
  have dst : c.cpu.regs.get .rdx = st.site.dst.address l :=
    entry.last _ (by simp only [Site.arg2, op])
  refine ⟨h.returns, h.stack, h.live, h.status, h.saved, ?_, ?_⟩
  · have value := h.value
    change values (byteView out.mem) (c.cpu.regs.get .rdx) =
      BlsFp12Mul.reference (element (byteView c.cpu.mem) (c.cpu.regs.get .rdi)) (element (byteView c.cpu.mem) (c.cpu.regs.get .rsi)) at value
    rw [dst, src, arg] at value
    simpa only [Site.expected, op] using value
  · intro p outside away
    apply congrArg some
    apply congrArg (Prod.mk _)
    apply h.frame
    · exact fun hit => outside (entry.inside 2920 (by decide) p hit)
    · change ¬(whole (c.cpu.regs.get .rdx)).Contains p
      rw [dst]
      exact away

theorem multiply_pair {base : Val} {x y : Cpu} {a b : Authority} {l : Layout} {st : Stage} {r : Slot}
    (c d : BlsFp12MulStandard.X86_64.Invocation base) (op : st.site.op = .multiply r)
    (left : AtCall x l st c.cpu) (right : AtCall y l st d.cpu) (sp : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (pc : x.rip = y.rip) (ga : Subset c.authority a) (gb : Subset d.authority b) :
    Paired x y a b l st.site c.cpu d.cpu := by
  have same : BlsFp12MulStandard.X86_64.Public c.cpu d.cpu :=
    ⟨left.first.trans right.first.symm, left.middle.trans right.middle.symm,
      (left.last (.data st.site.dst) (by simp [Site.arg2, op])).trans
        (right.last _ (by simp [Site.arg2, op])).symm,
      sp, left.link.trans (by rw [pc]; exact right.link.symm)⟩
  obtain ⟨s,t,events,count,one,two,a,b⟩ := BlsFp12MulStandard.X86_64.paired c d same
  refine ⟨s,t,events, by simpa only [childBudget, op] using count,

    ?_, ?_, multiply_return op left a,multiply_return op right b⟩
  · rw [← List.append_nil events]
    exact .multiply (by rw [left.pc, callee, op, Op.x86Delta]; cases hasADX <;> rfl) ga one (.nil _)
  · rw [← List.append_nil events]
    exact .multiply (by rw [right.pc, callee, op, Op.x86Delta]; cases hasADX <;> rfl) gb two (.nil _)

end Crypto.BlsFinalExponentiation.X86_64
