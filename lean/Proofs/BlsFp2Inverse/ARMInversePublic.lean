import Proofs.BlsFp2Inverse.ARMStage

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFpNeg (modulus)

structure SamePublic (s t : State) : Prop where
  sp : s.sp = t.sp
  input : s.readReg64 .x0 = t.readReg64 .x0
  output : s.readReg64 .x1 = t.readReg64 .x1
  link : s.readReg64 .lr = t.readReg64 .lr

theorem SamePublic.layout {s t : State} (same : SamePublic s t) : layout s = layout t := by
  unfold Crypto.BlsFp2Inverse.ARM64.layout
  rw [same.sp, same.input, same.output]

theorem inverse_stage_pair {base : Address} (c d : Invocation base) {s t : State}
    (same : SamePublic c.cpu d.cpu)
    (heldS : Pointers c.cpu s) (heldT : Pointers d.cpu t)
    (ctxS : CallContext c s) (ctxT : CallContext d t)
    (pcS : s.pc = base + BitVec.ofNat 64 (setupOffset .invertNorm))
    (pcT : t.pc = base + BitVec.ofNat 64 (setupOffset .invertNorm))
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (canonicalS : fieldValue s.mem (layout c.cpu).output < modulus)
    (canonicalT : fieldValue t.mem (layout d.cpu).output < modulus) :
    ∃ outS outT trace, trace.length ≤ Crypto.BlsFpInverse.ARM64.Standard.instructionBound + 3 ∧
      LinkedExecution (imageAt base) s trace outS ∧ LinkedExecution (imageAt base) t trace outT ∧
      Stage c .invertNorm s outS ∧ Stage d .invertNorm t outT := by
  have incomingS := inverse_entry c heldS pcS liveS canonicalS
  have incomingT := inverse_entry d heldT pcT liveT canonicalT
  have childS := inverse_ready c incomingS (enter_context ctxS .invertNorm)
  have childT := inverse_ready d incomingT (enter_context ctxT .invertNorm)
  have inputs : (entered .invertNorm s).readReg64 .x0 = (entered .invertNorm t).readReg64 .x0 := by
    rw [incomingS.input, incomingT.input, same.layout]
  have outputs : (entered .invertNorm s).readReg64 .x1 = (entered .invertNorm t).readReg64 .x1 := by
    rw [incomingS.output, incomingT.output, same.layout]
  have stack : (entered .invertNorm s).sp = (entered .invertNorm t).sp := by
    rw [incomingS.stack, incomingT.stack, same.layout]
  have link := (callee_pc .invertNorm pcS).2.trans (callee_pc .invertNorm pcT).2.symm
  have shared : Crypto.BlsFpInverse.ARM64.Standard.SamePublic (inverseInvocation childS) (inverseInvocation childT) := by
    refine ⟨stack, ?_, ?_, ?_⟩
    · change (Crypto.BlsFpInverse.ARM64.Standard.inputArea (inverseView base (entered .invertNorm s))).base =
        (Crypto.BlsFpInverse.ARM64.Standard.inputArea (inverseView base (entered .invertNorm t))).base
      simpa only [inverse_view_input] using inputs
    · change (Crypto.BlsFpInverse.ARM64.Standard.outputArea (inverseView base (entered .invertNorm s))).base =
        (Crypto.BlsFpInverse.ARM64.Standard.outputArea (inverseView base (entered .invertNorm t))).base
      simpa only [inverse_view_output] using outputs
    · simpa only [inverseInvocation, inverseView, Crypto.BlsFp12Mul.ARM64.view_reg] using link
  obtain ⟨u, v, middle, bound, workS, workT, resultS, resultT⟩ := inverse_pair childS childT shared
  have there := prefix_trace_run .invertNorm pcT (ctxT.loaded .wrapper) liveT
  have here := prefix_trace_run .invertNorm pcS (ctxS.loaded .wrapper) liveS
  have front : prefixTrace .invertNorm s = prefixTrace .invertNorm t := by
    apply prefix_public _ _ pcS pcT
    rw [heldS.stack, heldT.stack, same.layout]
  rw [← front] at there
  have fullS := here.append workS
  have fullT := there.append workT
  refine ⟨u, v, _, ?_, fullS, fullT, finish_inverse c heldS ctxS pcS fullS resultS,
    finish_inverse d heldT ctxT pcT fullT resultT⟩
  have length : (prefixTrace .invertNorm s).length = 3 := by
    simp [prefixTrace, arguments, Site.arguments, Crypto.HMACSHA256.ARM64.decodedEvents]
  simp only [List.length_append, length]
  omega

end Crypto.BlsFp2Inverse.ARM64
