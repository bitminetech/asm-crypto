import Proofs.BlsG1Uncompress.ARMRoot

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view_mem)
open Crypto.BlsG2Compress.ARM64 (field_words_view)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)

private theorem root_context {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s CallSite.sqrt.start) (ctx : Context base c.cpu s) :
    Context base c.cpu (entered .sqrt s) := by
  have transfer := entered_effect .sqrt base s cur.pc
  have invoke := invoke_segment .sqrt cur.pc (ctx.loaded .wrapper) cur.live
  exact ctx.advance invoke (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) transfer.memory)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) transfer.memory)

private noncomputable def rootChild {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s CallSite.sqrt.start) (ctx : Context base c.cpu s)
    (canonical : (readWords s.mem (rhsArea c.cpu).base).value < modulus) :
    Crypto.BlsFpSqrt.ARM64.Standard.Invocation (sqrtAt base) := by
  have args := entered_effect .sqrt base s cur.pc
  have geo := sqrt_geometry cur.pc cur.stack
  exact rootInvocationAt c (entered .sqrt s) geo (root_context c cur ctx) (args.live.trans cur.live)
    args.pc (args.stack.trans cur.stack) args.link (by rw [args.memory]; exact canonical)

private theorem input_value {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s CallSite.sqrt.start) (ctx : Context base c.cpu s)
    (canonical : (readWords s.mem (rhsArea c.cpu).base).value < modulus) :
    Crypto.BlsFpSqrt.ARM64.Standard.inputValue (rootChild c cur ctx canonical).cpu =
      (readWords s.mem (rhsArea c.cpu).base).value := by
  have args := entered_effect .sqrt base s cur.pc
  have geo := sqrt_geometry cur.pc cur.stack
  change (readWords (rootView base (entered .sqrt s)).mem
    (Crypto.BlsFpSqrt.ARM64.Standard.inputArea (entered .sqrt s)).base).value = _
  rw [rootView, view_mem, field_words_view, geo.source, args.memory]

private theorem outcome {base : Address} (c : Invocation base) {s out : State}
    (cur : Cursor base c.cpu s CallSite.sqrt.start) (facts : PhysicalRoot base (entered .sqrt s) out) :
    RootOutcome base c.cpu s out := by
  let e := entered .sqrt s
  have args := entered_effect .sqrt base s cur.pc
  have geo := sqrt_geometry cur.pc cur.stack
  have argument : Crypto.BlsFpSqrt.ARM64.Standard.inputValue e = (readWords s.mem (rhsArea c.cpu).base).value := by
    rw [Crypto.BlsFpSqrt.ARM64.Standard.inputValue, geo.source, args.memory]
  have cursor : Cursor base c.cpu out (CallSite.sqrt.offset + 4) :=
    ⟨facts.returns.trans args.link, facts.stack.trans (args.stack.trans cur.stack),
      (facts.saved 19 (by decide)).trans (args.input.trans cur.inputPointer),
      (facts.saved 20 (by decide)).trans (args.output.trans cur.outputPointer),
      (facts.saved 21 (by decide)).trans (args.header.trans cur.header), facts.live⟩
  refine ⟨cursor, facts.code.trans (congrArg _ argument), ?_, ?_, ?_⟩
  · intro n accepted
    have result := facts.value n (argument.symm ▸ accepted)
    rwa [geo.destination] at result
  · intro rejected p held
    have same := facts.failure (argument.symm ▸ rejected) p (by rwa [geo.destination])
    exact same.trans (congrArg (fun m : Arm64.Memory => m.read8 p) args.memory)
  · intro p spillAway outAway
    have outer : ¬(Crypto.BlsFpSqrt.ARM64.Standard.scope (sqrtAt base) e).exclusive p := by
      change ¬((Crypto.BlsFpSqrt.ARM64.Standard.outputArea e).Contains p ∨
        (Crypto.BlsFpSqrt.ARM64.Standard.frame e).Contains p)
      rw [geo.stack, geo.destination]
      exact fun h => h.elim outAway spillAway
    exact (facts.frame p outer).trans (congrArg (fun m : Arm64.Memory => m.cells p) args.memory)

theorem paired_root_call {base : Address} (a b : Invocation base) {s t : State}
    (left : Cursor base a.cpu s CallSite.sqrt.start) (right : Cursor base b.cpu t CallSite.sqrt.start)
    (ctxA : Context base a.cpu s) (ctxB : Context base b.cpu t) (stack : a.cpu.sp = b.cpu.sp)
    (canonicalA : (readWords s.mem (rhsArea a.cpu).base).value < modulus)
    (canonicalB : (readWords t.mem (rhsArea b.cpu).base).value < modulus)
    (inputSame : (readWords s.mem (rhsArea a.cpu).base).value = (readWords t.mem (rhsArea b.cpu).base).value) :
    ∃ outA outB trace, trace.length ≤ 3 + Crypto.BlsFpSqrt.ARM64.Standard.instructionBound ∧
      LinkedExecution (imageAt base) s trace outA ∧ LinkedExecution (imageAt base) t trace outB ∧
      RootOutcome base a.cpu s outA ∧ RootOutcome base b.cpu t outB := by
  let p := rootChild a left ctxA canonicalA
  let q := rootChild b right ctxB canonicalB
  have ga := sqrt_geometry left.pc left.stack
  have gb := sqrt_geometry right.pc right.stack
  have ep := entered_effect .sqrt base s left.pc
  have eq := entered_effect .sqrt base t right.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 304#64) stack
  have same : Crypto.BlsFpSqrt.ARM64.Standard.SamePublic p q := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change (entered .sqrt s).sp = (entered .sqrt t).sp
      rw [ep.stack, eq.stack, left.stack, right.stack, work]
    · change (Crypto.BlsFpSqrt.ARM64.Standard.inputArea (entered .sqrt s)).base =
        (Crypto.BlsFpSqrt.ARM64.Standard.inputArea (entered .sqrt t)).base
      rw [ga.source, gb.source, rhs_base, rhs_base, work]
    · change (Crypto.BlsFpSqrt.ARM64.Standard.outputArea (entered .sqrt s)).base =
        (Crypto.BlsFpSqrt.ARM64.Standard.outputArea (entered .sqrt t)).base
      rw [ga.destination, gb.destination, y_base, y_base, work]
    · change (entered .sqrt s).readReg64 .lr = (entered .sqrt t).readReg64 .lr
      rw [ep.link, eq.link]
    · unfold Crypto.BlsFpSqrt.ARM64.Standard.accepted
      rw [input_value a left ctxA canonicalA, input_value b right ctxB canonicalB, inputSame]
  obtain ⟨outA, outB, tail, bound, bodyA, bodyB, resultA, resultB⟩ :=
    paired_root_physical (entered .sqrt s) (entered .sqrt t) p q rfl rfl same
  have invokeA := invoke_segment .sqrt left.pc (ctxA.loaded .wrapper) left.live
  have invokeB := invoke_segment .sqrt right.pc (ctxB.loaded .wrapper) right.live
  rw [sqrt_observations base s left.pc, left.stack] at invokeA
  rw [sqrt_observations base t right.pc, right.stack, ← work] at invokeB
  refine ⟨outA, outB, _, ?_, invokeA.append (embed_sqrt bodyA), invokeB.append (embed_sqrt bodyB),
    outcome a left resultA, outcome b right resultB⟩
  rw [List.length_append, invoke_events_length]
  exact Nat.add_le_add_left bound 3

end Crypto.BlsG1Uncompress.ARM64
