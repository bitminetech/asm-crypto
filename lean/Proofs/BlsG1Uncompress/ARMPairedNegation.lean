import Proofs.BlsG1Uncompress.ARMNegation

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem paired_negate_y {base : Address} (a b : Invocation base) {s t : State}
    (left : Cursor base a.cpu s CallSite.negate.start) (right : Cursor base b.cpu t CallSite.negate.start)
    (ctxA : Context base a.cpu s) (ctxB : Context base b.cpu t) (stack : a.cpu.sp = b.cpu.sp)
    (canonicalA : (readWords s.mem (rhsArea a.cpu).base).value < modulus)
    (canonicalB : (readWords t.mem (rhsArea b.cpu).base).value < modulus) :
    ∃ outA outB trace, trace.length = 3 + Crypto.BlsFpNeg.ARM64.Standard.Actual.fullCode.length ∧
      LinkedExecution (imageAt base) s trace outA ∧ LinkedExecution (imageAt base) t trace outB ∧
      Negated base a.cpu s outA ∧ Negated base b.cpu t outB := by
  obtain ⟨outA, traceA, runA, replayA, resultA⟩ := negate_y_replay a left ctxA canonicalA
  obtain ⟨outB, traceB, runB, replayB, resultB⟩ := negate_y_replay b right ctxB canonicalB
  have ep := entered_effect .negate base s left.pc
  have eq := entered_effect .negate base t right.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 304#64) stack
  have same : Crypto.AES128CTR.ARM64.PublicRegisters (Crypto.BlsFpNeg.ARM64.StandardTrace.publicArgsFor 16 false)
      (entered .negate s) (entered .negate t) := by
    refine ⟨ep.pc.trans eq.pc.symm, ?_, ?_⟩
    · rw [ep.stack, eq.stack, left.stack, right.stack, work]
    · intro r member
      simp [Crypto.BlsFpNeg.ARM64.StandardTrace.publicArgsFor] at member
      rcases member with h | h | h <;> subst r
      · change (entered .negate s).readReg64 .x0 = (entered .negate t).readReg64 .x0
        rw [ep.first, eq.first]
        change s.sp + 144#64 = t.sp + 144#64
        rw [left.stack, right.stack, work]
      · change (entered .negate s).readReg64 .x1 = (entered .negate t).readReg64 .x1
        rw [ep.second, eq.second]
        change s.sp + 48#64 = t.sp + 48#64
        rw [left.stack, right.stack, work]
      · change (entered .negate s).readReg64 .lr = (entered .negate t).readReg64 .lr
        rw [ep.link, eq.link]
  have tail := Crypto.BlsFpNeg.ARM64.Standard.Actual.public_trace replayA replayB same
  have head : invokeEvents .negate s = invokeEvents .negate t := by
    rw [negate_observations base s left.pc, negate_observations base t right.pc,
      left.stack, right.stack, work]
  rw [← tail, ← head] at runB
  refine ⟨outA, outB, _, ?_, runA, runB, resultA, resultB⟩
  rw [List.length_append, negate_observations base s left.pc, invoke_events_length, replayA.event_count]
  rfl

end Crypto.BlsG1Uncompress.ARM64
