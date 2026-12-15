import Proofs.BlsFinalExponentiation.X86Child

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsFp12Conjugate (Limbs conjugated_value)
open Crypto.BlsFp12Conjugate.X86_64 (Invocation complete prepared_effect_of ready_callee after_neg
  serial_abi serial_words serial_outside input output native_path Trace Routes public_trace)

variable [FeatureProfile]

theorem conjugate_return {base : Val} {x : Cpu} {l : Layout} {st : Stage}
    {c : Invocation base} (op : st.site.op = .conjugate) (entry : AtCall x l st c.cpu) :
    Returned l st.site c.cpu (complete c.cpu) := by
  have src : input c.cpu = st.site.src.address l := entry.first
  have dst : output c.cpu = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using entry.middle
  have p := prepared_effect_of c.cpu c.boundary
  have ready := ready_callee c.cpu c.boundary p
  have done := after_neg c.cpu ready
  have fin := serial_abi c.cpu c.boundary p ready done
  refine ⟨fin.pc,fin.stack,fin.live,fin.statusCode,fin.saved,?_,?_⟩
  · have value := (congrArg Limbs.values (serial_words c.cpu c.boundary p ready done fin)).trans
      (conjugated_value _ c.boundary.canonicalInput)
    rw [src, dst] at value
    simp only [Site.expected, op]
    exact value
  · intro addr outside away
    apply serial_outside c.cpu c.boundary p ready done fin
    rintro (w | stk)
    · rw [dst] at w
      exact away w
    · exact outside (entry.inside 192 (by decide) addr stk)

omit [FeatureProfile] in
private theorem conjugate_run {base : Val} (c : Invocation base) :
    ∃ t : BlsFp12Conjugate.X86_64.Trace, Routes c.cpu c.borrowed t ∧
      BlsFp12Conjugate.X86_64.Path c.cpu c.borrowed c.cpu t.events (complete c.cpu) := by
  have p := prepared_effect_of c.cpu c.boundary
  have ready := ready_callee c.cpu c.boundary p
  have done := after_neg c.cpu ready
  exact native_path c.cpu c.boundary c.grants c.mapped p ready done (serial_abi c.cpu c.boundary p ready done)

theorem conjugate_pair {base : Val} {x y : Cpu} {a b : Authority} {l : Layout} {st : Stage}
    (c d : Invocation base) (op : st.site.op = .conjugate)
    (left : AtCall x l st c.cpu) (right : AtCall y l st d.cpu)
    (sp : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (pc : x.rip = y.rip) (ga : Subset c.borrowed a) (gb : Subset d.borrowed b) :
    Paired x y a b l st.site c.cpu d.cpu := by
  have same : BlsFp12Conjugate.X86_64.SamePublic c.cpu d.cpu :=
    ⟨c.pc.trans d.pc.symm, sp, left.middle.trans right.middle.symm, left.first.trans right.first.symm,
      left.link.trans (by rw [pc]; exact right.link.symm)⟩
  obtain ⟨p,u,one⟩ := conjugate_run c
  obtain ⟨q,v,two⟩ := conjugate_run d
  have eq := public_trace u v c.boundary d.boundary same
  rw [← eq] at two
  refine ⟨_,_,p.events,by rw [u.count,op]; exact le_rfl, ?_, ?_,
    conjugate_return (c := c) op left,conjugate_return (c := d) op right⟩
  · rw [← List.append_nil p.events]
    exact .conjugate (by rw [left.pc, callee, op, Op.x86Delta]; rfl) ga one (.nil _)
  · rw [← List.append_nil p.events]
    exact .conjugate (by rw [right.pc, callee, op, Op.x86Delta]; rfl) gb two (.nil _)

end Crypto.BlsFinalExponentiation.X86_64
