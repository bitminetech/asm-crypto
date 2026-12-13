import Proofs.BlsFp2Inverse.X86Multiply
import Proofs.BlsFp2Inverse.X86Return
import Proofs.BlsFp2Inverse.X86TraceBound

namespace Crypto.BlsFp2Inverse.X86_64
set_option maxRecDepth 6000

open X86 Crypto.Baseline

variable {fast : Bool}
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

structure Ready {base : Val} (c : Invocation fast base) (site : Site) (s : Cpu) : Prop where
  ptrs : WrapperPointers c.cpu s
  live : s.ms = none
  context : CallContext c s
  pc : s.rip = base + BitVec.ofNat 64 (setupOffset site)

theorem Stage.next {base : Val} {c : Invocation fast base} {site : Site} {s t : Cpu} (step : Stage c site s t)
    (next : Site) (offset : site.x86Offset + 5 = setupOffset next) : Ready c next t :=
  ⟨step.ptrs, step.live, step.context, by rw [step.pc, resume, offset]⟩

theorem Stage.values {base : Val} {c : Invocation fast base} {site : Site} {s t : Cpu} (step : Stage c site s t) :
    CallValues site (valueAt (layout c.cpu) (byteView s.mem)) (valueAt (layout c.cpu) (byteView t.mem)) :=
  ARM64.memory_step_values (valid_layout c) (slot_nested_apart c) step.transaction

theorem Stage.canonical {base : Val} {c : Invocation fast base} {site : Site} {s t : Cpu} (step : Stage c site s t) :
    valueAt (layout c.cpu) (byteView t.mem) site.destination < modulus :=
  step.values.value.symm ▸ value_canonical site _

theorem prefix_public {base : Val} {c d : Invocation fast base} {site : Site} {s t : Cpu}
    (same : Public c.cpu d.cpu) (a : Ready c site s) (b : Ready d site t) {e f : List Event}
    (first : Crypto.Poly1305.X86_64.Replay (codeBytes fast .wrapper) base c.authority s (arguments site) e (actualArgs site s))
    (second : Crypto.Poly1305.X86_64.Replay (codeBytes fast .wrapper) base d.authority t (arguments site) f (actualArgs site t)) :
    prefixTrace fast site s e = prefixTrace fast site t f := by
  have code := a.pc.trans b.pc.symm
  have stack := a.ptrs.work.trans ((congrArg Layout.temporary same.layout).trans b.ptrs.work.symm)
  have equalSetup := (fragment_observed first (args_scalar site)).trans
    ((args_public site code a.live b.live).trans (fragment_observed second (args_scalar site)).symm)
  have argPC := (argument_pc site base s a.live a.pc).trans (argument_pc site base t b.live b.pc).symm
  have argSP := (arguments_effect site s a.live).stack.trans
    (stack.trans (arguments_effect site t b.live).stack.symm)
  simp only [prefixTrace, equalSetup, argPC, callAccess, argSP]

def Both {base : Val} (c d : Invocation fast base) (site : Site) (s t : Cpu) : Prop :=
  ∃ outS outT trace, trace.length ≤ siteBound fast site ∧ LinkedReplay (family fast base) c.authority s trace outS ∧
    LinkedReplay (family fast base) d.authority t trace outT ∧ Stage c site s outS ∧ Stage d site t outT

theorem paired_mul {base : Val} {c d : Invocation fast base} {site : Site} {s t : Cpu}
    (kind : site.operation = .multiply) (same : Public c.cpu d.cpu)
    (a : Ready c site s) (b : Ready d site t)
    (rightS : valueAt (layout c.cpu) (byteView s.mem) (rightSlot site) < modulus)
    (rightT : valueAt (layout d.cpu) (byteView t.mem) (rightSlot site) < modulus) :
    Both c d site s t := by
  obtain ⟨outS, ps, es, preS, inS, traceS, runS, resultS⟩ :=
    run_multiply_stage site kind a.ptrs a.live a.context a.pc rightS
  obtain ⟨outT, pt, et, preT, inT, traceT, runT, resultT⟩ :=
    run_multiply_stage site kind b.ptrs b.live b.context b.pc rightT
  have sa := mul_pointers kind (child_registers (fast := fast) site base a.ptrs a.live)
  have sb := mul_pointers kind (child_registers (fast := fast) site base b.ptrs b.live)
  have sp : (actualEntry fast site base s).regs.get .rsp =
      (actualEntry fast site base t).regs.get .rsp := by rw [sa.stack, sb.stack, same.stack]
  have dst : (actualEntry fast site base s).regs.get .rdx =
      (actualEntry fast site base t).regs.get .rdx := by rw [sa.result, sb.result, same.layout]
  have lhs : (actualEntry fast site base s).regs.get .rdi =
      (actualEntry fast site base t).regs.get .rdi := by rw [sa.left, sb.left, same.layout]
  have rhs : (actualEntry fast site base s).regs.get .rsi =
      (actualEntry fast site base t).regs.get .rsi := by rw [sa.right, sb.right, same.layout]
  have scalar : mulObserve fast (actualEntry fast site base s) =
      mulObserve fast (actualEntry fast site base t) := by
    cases fast
    · change Crypto.BlsFpMul.X86_64.StandardCall.observe Crypto.BlsFpMul.X86_64.StandardCall.stagedCode (actualEntry false site base s) = Crypto.BlsFpMul.X86_64.StandardCall.observe Crypto.BlsFpMul.X86_64.StandardCall.stagedCode (actualEntry false site base t)
      have left : Crypto.BlsFpMul.X86_64.StandardCall.Inputs (actualEntry false site base s) (codeBase false base .multiply) := inS
      have right : Crypto.BlsFpMul.X86_64.StandardCall.Inputs (actualEntry false site base t) (codeBase false base .multiply) := inT
      have pointers : Crypto.BlsFpMul.X86_64.StandardCall.PublicPointers (actualEntry false site base s) (actualEntry false site base t) := ⟨sp, dst, lhs, rhs⟩
      have trace := Crypto.BlsFpMul.X86_64.StandardCall.public_trace (s := actualEntry false site base s) (t := actualEntry false site base t) (base := codeBase false base .multiply) left right pointers
      exact trace
    · change Crypto.BlsFpMul.X86_64.ADX.observe Crypto.BlsFpMul.X86_64.ADX.stagedCode (actualEntry true site base s) = Crypto.BlsFpMul.X86_64.ADX.observe Crypto.BlsFpMul.X86_64.ADX.stagedCode (actualEntry true site base t)
      have left : Crypto.BlsFpMul.X86_64.ADX.Inputs (actualEntry true site base s) (codeBase true base .multiply) := inS
      have right : Crypto.BlsFpMul.X86_64.ADX.Inputs (actualEntry true site base t) (codeBase true base .multiply) := inT
      have pointers : Crypto.BlsFpMul.X86_64.ADX.PublicPointers (actualEntry true site base s) (actualEntry true site base t) := ⟨sp, dst, lhs, rhs⟩
      have trace := Crypto.BlsFpMul.X86_64.ADX.public_trace (s := actualEntry true site base s) (t := actualEntry true site base t) (base := codeBase true base .multiply) left right pointers
      exact trace
  have child := traceS.trans (scalar.trans traceT.symm)
  have wrapper := prefix_public same a b preS preT
  rw [← wrapper, ← child] at runT
  have count : es.length ≤ leafBound fast site.operation := by
    rw [traceS, mul_trace_length, kind]
    exact Nat.le_refl _
  exact ⟨outS, outT, _, stage_trace_bound preS count, runS, runT, resultS, resultT⟩

theorem paired_inv {base : Val} {c d : Invocation fast base} {s t : Cpu}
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
  change LinkedReplay (family fast base) d.authority t (prefixTrace fast .invertNorm t _ ++ trace) outT at bothT
  rw [← equal] at bothT
  exact ⟨outS, outT, _, stage_trace_bound preS bound, bothS, bothT, tailS, tailT⟩

theorem paired_add {base : Val} {c d : Invocation fast base} {s t : Cpu}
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
  let x := actualEntry fast .norm base s
  let y := actualEntry fast .norm base t
  have ra := child_registers (fast := fast) .norm base a.ptrs a.live
  have rb := child_registers (fast := fast) .norm base b.ptrs b.live
  have dstX : x.regs.get .rdx = ((Slot.output 0).area (layout c.cpu)).base := ra.dest
  have dstY : y.regs.get .rdx = ((Slot.output 0).area (layout d.cpu)).base := rb.dest
  have srcX : x.regs.get .rdi = ((Slot.temporary 0).area (layout c.cpu)).base ∧
      x.regs.get .rsi = ((Slot.temporary 48).area (layout c.cpu)).base := by
    simpa [Site.sources] using ra.sources
  have srcY : y.regs.get .rdi = ((Slot.temporary 0).area (layout d.cpu)).base ∧
      y.regs.get .rsi = ((Slot.temporary 48).area (layout d.cpu)).base := by
    simpa [Site.sources] using rb.sources
  have sameAddress : Crypto.BlsFpAdd.X86_64.Standard.EntryPublic x y := by
    exact ⟨ra.pc.trans rb.pc.symm, by rw [srcX.1, srcY.1, same.layout],
      by rw [srcX.2, srcY.2, same.layout], by rw [dstX, dstY, same.layout],
      by rw [show x.regs.get .rsp = _ from ra.nested, show y.regs.get .rsp = _ from rb.nested, same.stack]⟩
  have child := Crypto.BlsFpAdd.X86_64.Standard.entry_public scalarS scalarT ra.live rb.live sameAddress
    (ra.pc.trans (target_image fast base .norm))
  have wrapper := prefix_public same a b preS preT
  rw [← wrapper, ← child] at runT
  exact ⟨outS, outT, _, stage_trace_bound preS (Nat.le_of_eq (add_trace_length scalarS)), runS, runT, resS, resT⟩

theorem paired_neg {base : Val} {c d : Invocation fast base} {s t : Cpu}
    (same : Public c.cpu d.cpu) (a : Ready c .imag s) (b : Ready d .imag t)
    (validS : valueAt (layout c.cpu) (byteView s.mem) (.temporary 48) < modulus)
    (validT : valueAt (layout d.cpu) (byteView t.mem) (.temporary 48) < modulus) :
    Both c d .imag s t := by
  obtain ⟨outS, ps, es, preS, scalarS, runS, resS⟩ :=
    run_negate_stage a.ptrs a.live a.context a.pc validS
  obtain ⟨outT, pt, et, preT, scalarT, runT, resT⟩ :=
    run_negate_stage b.ptrs b.live b.context b.pc validT
  let x := actualEntry fast .imag base s
  let y := actualEntry fast .imag base t
  have ra := child_registers (fast := fast) .imag base a.ptrs a.live
  have rb := child_registers (fast := fast) .imag base b.ptrs b.live
  have dstX : x.regs.get .rsi = ((Slot.output 48).area (layout c.cpu)).base := ra.dest
  have dstY : y.regs.get .rsi = ((Slot.output 48).area (layout d.cpu)).base := rb.dest
  have srcX : x.regs.get .rdi = ((Slot.temporary 48).area (layout c.cpu)).base := by
    simpa [Site.sources] using ra.sources
  have srcY : y.regs.get .rdi = ((Slot.temporary 48).area (layout d.cpu)).base := by
    simpa [Site.sources] using rb.sources
  have sameAddress : Crypto.BlsFpNeg.X86_64.Standard.ActualRules.EntryPublic x y := by
    constructor
    · exact ra.pc.trans rb.pc.symm
    · change x.regs.get .rdi = y.regs.get .rdi
      rw [srcX, srcY, same.layout]
    · change x.regs.get .rsi = y.regs.get .rsi
      rw [dstX, dstY, same.layout]
    · change x.regs.get .rsp = y.regs.get .rsp
      rw [ra.nested, rb.nested, same.stack]
  have child := Crypto.BlsFpNeg.X86_64.Standard.ActualRules.entry_public scalarS scalarT ra.live rb.live sameAddress
    (ra.pc.trans (target_image fast base .imag))
  have wrapper := prefix_public same a b preS preT
  rw [← wrapper, ← child] at runT
  exact ⟨outS, outT, _, stage_trace_bound preS (Nat.le_of_eq (neg_trace_length scalarS)), runS, runT, resS, resT⟩

end Crypto.BlsFp2Inverse.X86_64
