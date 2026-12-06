import Proofs.BlsFp2Inverse.X86Multiply
import Proofs.BlsFp2Inverse.X86Return
import Proofs.BlsFp2Inverse.X86TraceBound

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp2Inverse.ARM64 (valueAt)
open Crypto.BlsFpNeg (modulus)

structure Public (s t : Cpu) : Prop where
  input : s.regs.get .rdi = t.regs.get .rdi
  output : s.regs.get .rsi = t.regs.get .rsi
  stack : s.regs.get .rsp = t.regs.get .rsp
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

theorem Public.layout {s t : Cpu} (same : Public s t) : layout s = layout t := by
  simp only [X86_64.layout, same.input, same.output, same.stack]

structure Ready {base : Val} (c : Invocation base) (site : Site) (s : Cpu) : Prop where
  ptrs : WrapperPointers c.cpu s
  live : s.ms = none
  context : CallContext c s
  pc : s.rip = base + BitVec.ofNat 64 (setupOffset site)

theorem Stage.next {base : Val} {c : Invocation base} {site : Site} {s t : Cpu} (step : Stage c site s t)
    (next : Site) (offset : site.x86Offset + 5 = setupOffset next) : Ready c next t :=
  ⟨step.ptrs, step.live, step.context, by rw [step.pc, resume, offset]⟩

theorem Stage.values {base : Val} {c : Invocation base} {site : Site} {s t : Cpu} (step : Stage c site s t) :
    CallValues site (valueAt (layout c.cpu) (byteView s.mem)) (valueAt (layout c.cpu) (byteView t.mem)) :=
  ARM64.memory_step_values (valid_layout c) (slot_nested_apart c) step.transaction

theorem Stage.canonical {base : Val} {c : Invocation base} {site : Site} {s t : Cpu} (step : Stage c site s t) :
    valueAt (layout c.cpu) (byteView t.mem) site.destination < modulus :=
  step.values.value.symm ▸ value_canonical site _

theorem prefix_public {base : Val} {c d : Invocation base} {site : Site} {s t : Cpu}
    (same : Public c.cpu d.cpu) (a : Ready c site s) (b : Ready d site t) {e f : List Event}
    (first : Crypto.Poly1305.X86_64.Replay x86Instructions base c.authority s (arguments site) e (actualArgs site s))
    (second : Crypto.Poly1305.X86_64.Replay x86Instructions base d.authority t (arguments site) f (actualArgs site t)) :
    prefixTrace site s e = prefixTrace site t f := by
  have code := a.pc.trans b.pc.symm
  have stack := a.ptrs.work.trans ((congrArg Layout.temporary same.layout).trans b.ptrs.work.symm)
  have equalSetup := (fragment_observed first (args_scalar site)).trans
    ((args_public site code a.live b.live).trans (fragment_observed second (args_scalar site)).symm)
  have argPC := (argument_pc site base s a.live a.pc).trans (argument_pc site base t b.live b.pc).symm
  have argSP := (arguments_effect site s a.live).stack.trans
    (stack.trans (arguments_effect site t b.live).stack.symm)
  simp only [prefixTrace, equalSetup, argPC, callAccess, argSP]

def Both {base : Val} (c d : Invocation base) (site : Site) (s t : Cpu) : Prop :=
  ∃ outS outT trace, trace.length ≤ siteBound site ∧ LinkedReplay (family base) c.authority s trace outS ∧
    LinkedReplay (family base) d.authority t trace outT ∧ Stage c site s outS ∧ Stage d site t outT

theorem paired_mul {base : Val} {c d : Invocation base} {site : Site} {s t : Cpu}
    (kind : site.operation = .multiply) (same : Public c.cpu d.cpu)
    (a : Ready c site s) (b : Ready d site t)
    (rightS : valueAt (layout c.cpu) (byteView s.mem) (rightSlot site) < modulus)
    (rightT : valueAt (layout d.cpu) (byteView t.mem) (rightSlot site) < modulus) :
    Both c d site s t := by
  obtain ⟨outS, ps, es, preS, inS, traceS, runS, resultS⟩ :=
    run_multiply_stage site kind a.ptrs a.live a.context a.pc rightS
  obtain ⟨outT, pt, et, preT, inT, traceT, runT, resultT⟩ :=
    run_multiply_stage site kind b.ptrs b.live b.context b.pc rightT
  have sa := mul_pointers kind (child_registers site base a.ptrs a.live)
  have sb := mul_pointers kind (child_registers site base b.ptrs b.live)
  have pointers : Crypto.BlsFpMul.X86_64.PublicPointers (actualEntry site base s) (actualEntry site base t) := by
    exact ⟨by rw [sa.stack, sb.stack, same.stack], by rw [sa.result, sb.result, same.layout],
      by rw [sa.left, sb.left, same.layout], by rw [sa.right, sb.right, same.layout]⟩
  have child := traceS.trans ((Crypto.BlsFpMul.X86_64.public_trace inS inT pointers).trans traceT.symm)
  have wrapper := prefix_public same a b preS preT
  rw [← wrapper, ← child] at runT
  have count : es.length ≤ leafBound site.operation := by
    rw [traceS, mul_trace_length, kind]
    exact Nat.le_refl _
  exact ⟨outS, outT, _, stage_trace_bound preS count, runS, runT, resultS, resultT⟩

theorem paired_inv {base : Val} {c d : Invocation base} {s t : Cpu}
    (same : Public c.cpu d.cpu) (a : Ready c .invertNorm s) (b : Ready d .invertNorm t)
    (normS : valueAt (layout c.cpu) (byteView s.mem) (.output 0) < modulus)
    (normT : valueAt (layout d.cpu) (byteView t.mem) (.output 0) < modulus) :
    Both c d .invertNorm s t := by
  obtain ⟨_, preS, headS⟩ := prepare c .invertNorm (a.context.loaded .wrapper) a.live a.pc a.ptrs.work
  obtain ⟨_, preT, headT⟩ := prepare d .invertNorm (b.context.loaded .wrapper) b.live b.pc b.ptrs.work
  have atS := inverse_at a.ptrs a.live ((inverse_norm_value a.ptrs a.live).symm ▸ normS)
  have atT := inverse_at b.ptrs b.live ((inverse_norm_value b.ptrs b.live).symm ▸ normT)
  have ctxS := keep_context a.context headS
  have ctxT := keep_context b.context headT
  obtain ⟨outS, outT, trace, bound, childS, childT, valS, valT⟩ :=
    pair_inverse atS atT ctxS ctxT same.stack (congrArg Layout.output same.layout)
  have bothS := headS.append childS
  have bothT := headT.append childT
  have tailS := finish_inverse a.ptrs a.live atS ctxS valS bothS a.context
  have tailT := finish_inverse b.ptrs b.live atT ctxT valT bothT b.context
  have equal := prefix_public same a b preS preT
  change LinkedReplay (family base) d.authority t (prefixTrace .invertNorm t _ ++ trace) outT at bothT
  rw [← equal] at bothT
  exact ⟨outS, outT, _, stage_trace_bound preS bound, bothS, bothT, tailS, tailT⟩

theorem paired_add {base : Val} {c d : Invocation base} {s t : Cpu}
    (same : Public c.cpu d.cpu) (a : Ready c .norm s) (b : Ready d .norm t)
    (leftS : valueAt (layout c.cpu) (byteView s.mem) (.temporary 0) < modulus)
    (rightS : valueAt (layout c.cpu) (byteView s.mem) (.temporary 48) < modulus)
    (leftT : valueAt (layout d.cpu) (byteView t.mem) (.temporary 0) < modulus)
    (rightT : valueAt (layout d.cpu) (byteView t.mem) (.temporary 48) < modulus) :
    Both c d .norm s t := by
  obtain ⟨outS, ps, es, preS, scalarS, runS, resS⟩ :=
    run_add_stage a.ptrs a.live a.context a.pc leftS rightS
  obtain ⟨outT, pt, et, preT, scalarT, runT, resT⟩ :=
    run_add_stage b.ptrs b.live b.context b.pc leftT rightT
  let x := actualEntry .norm base s
  let y := actualEntry .norm base t
  have ra := child_registers .norm base a.ptrs a.live
  have rb := child_registers .norm base b.ptrs b.live
  have dstX : x.regs.get .rdi = ((Slot.output 0).area (layout c.cpu)).base := ra.dest
  have dstY : y.regs.get .rdi = ((Slot.output 0).area (layout d.cpu)).base := rb.dest
  have srcX : x.regs.get .rsi = ((Slot.temporary 0).area (layout c.cpu)).base ∧
      x.regs.get .rdx = ((Slot.temporary 48).area (layout c.cpu)).base := by
    simpa [Site.sources] using ra.sources
  have srcY : y.regs.get .rsi = ((Slot.temporary 0).area (layout d.cpu)).base ∧
      y.regs.get .rdx = ((Slot.temporary 48).area (layout d.cpu)).base := by
    simpa [Site.sources] using rb.sources
  have sameAddress : Crypto.BlsFpAdd.X86_64.SameAddress x y 0 := by
    constructor
    · exact ra.pc.trans rb.pc.symm
    · intro _
      exact ⟨by change x.regs.get .rsi = y.regs.get .rsi; rw [srcX.1, srcY.1, same.layout],
        by change x.regs.get .rdx = y.regs.get .rdx; rw [srcX.2, srcY.2, same.layout]⟩
    · change x.regs.get .rdi = y.regs.get .rdi
      rw [dstX, dstY, same.layout]
    · change x.regs.get .rsp = y.regs.get .rsp
      rw [ra.nested, rb.nested, same.stack]
  have child := Crypto.BlsFpAdd.X86_64.public_trace scalarS scalarT sameAddress (by exact ra.pc)
  have wrapper := prefix_public same a b preS preT
  rw [← wrapper, ← child] at runT
  exact ⟨outS, outT, _, stage_trace_bound preS (Nat.le_of_eq (add_trace_length scalarS)), runS, runT, resS, resT⟩

theorem paired_neg {base : Val} {c d : Invocation base} {s t : Cpu}
    (same : Public c.cpu d.cpu) (a : Ready c .imag s) (b : Ready d .imag t)
    (validS : valueAt (layout c.cpu) (byteView s.mem) (.temporary 48) < modulus)
    (validT : valueAt (layout d.cpu) (byteView t.mem) (.temporary 48) < modulus) :
    Both c d .imag s t := by
  obtain ⟨outS, ps, es, preS, scalarS, runS, resS⟩ :=
    run_negate_stage a.ptrs a.live a.context a.pc validS
  obtain ⟨outT, pt, et, preT, scalarT, runT, resT⟩ :=
    run_negate_stage b.ptrs b.live b.context b.pc validT
  let x := actualEntry .imag base s
  let y := actualEntry .imag base t
  have ra := child_registers .imag base a.ptrs a.live
  have rb := child_registers .imag base b.ptrs b.live
  have dstX : x.regs.get .rdi = ((Slot.output 48).area (layout c.cpu)).base := ra.dest
  have dstY : y.regs.get .rdi = ((Slot.output 48).area (layout d.cpu)).base := rb.dest
  have srcX : x.regs.get .rsi = ((Slot.temporary 48).area (layout c.cpu)).base := by
    simpa [Site.sources] using ra.sources
  have srcY : y.regs.get .rsi = ((Slot.temporary 48).area (layout d.cpu)).base := by
    simpa [Site.sources] using rb.sources
  have sameAddress : Crypto.BlsFpNeg.X86_64.SameAddress x y := by
    constructor
    · exact ra.pc.trans rb.pc.symm
    · change x.regs.get .rsi = y.regs.get .rsi
      rw [srcX, srcY, same.layout]
    · change x.regs.get .rdi = y.regs.get .rdi
      rw [dstX, dstY, same.layout]
    · change x.regs.get .rsp = y.regs.get .rsp
      rw [ra.nested, rb.nested, same.stack]
  have child := Crypto.BlsFpNeg.X86_64.public_trace scalarS scalarT sameAddress (by exact ra.pc)
  have wrapper := prefix_public same a b preS preT
  rw [← wrapper, ← child] at runT
  exact ⟨outS, outT, _, stage_trace_bound preS (Nat.le_of_eq (neg_trace_length scalarS)), runS, runT, resS, resT⟩

end Crypto.BlsFp2Inverse.X86_64
