import Proofs.BlsG1Uncompress.ARMSign

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)

private theorem sign_context {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s CallSite.sign.start) (ctx : Context base c.cpu s) :
    Context base c.cpu (entered .sign s) := by
  have transfer := entered_effect .sign base s cur.pc
  have invoke := invoke_segment .sign cur.pc (ctx.loaded .wrapper) cur.live
  exact ctx.advance invoke (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) transfer.memory)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) transfer.memory)

private noncomputable def signChild {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s CallSite.sign.start) (ctx : Context base c.cpu s)
    (canonical : (readWords s.mem (yArea c.cpu).base).value < modulus) :
    Crypto.BlsFpSignBit.ARM64.StandardCall.Invocation (signAt base) := by
  have transfer := entered_effect .sign base s cur.pc
  have geo := sign_geometry cur
  exact signInvocationAt c (entered .sign s) geo (sign_context c cur ctx) (transfer.live.trans cur.live)
    transfer.pc (transfer.stack.trans cur.stack) transfer.link (by rw [transfer.memory]; exact canonical)

private theorem outcome {base : Address} (c : Invocation base) {s out : State}
    (cur : Cursor base c.cpu s CallSite.sign.start) (signed : PhysicalSign base (entered .sign s) out) :
    SignOutcome base c.cpu s out := by
  let e := entered .sign s
  have transfer := entered_effect .sign base s cur.pc
  have bytes := sign_geometry cur
  have returned : Cursor base c.cpu out (CallSite.sign.offset + 4) :=
    ⟨signed.returns.trans transfer.link, signed.stack.trans (transfer.stack.trans cur.stack),
      (signed.saved 19 (by decide)).trans (transfer.input.trans cur.inputPointer),
      (signed.saved 20 (by decide)).trans (transfer.output.trans cur.outputPointer),
      (signed.saved 21 (by decide)).trans (transfer.header.trans cur.header), signed.live⟩
  refine ⟨returned, ?_, ?_⟩
  · have value := signed.value
    rwa [bytes.destination, bytes.source, transfer.memory] at value
  · intro p codeAway valueAway
    have outside : ¬(Crypto.BlsFpSignBit.ARM64.StandardCall.scope (signAt base) e).exclusive p := by
      change ¬((Crypto.BlsFpSignBit.ARM64.StandardCall.stackRegion e).Contains p ∨
        (Crypto.BlsFpSignBit.ARM64.StandardCall.outputRegion e).Contains p)
      rw [bytes.stack, bytes.destination]
      exact fun h => h.elim codeAway valueAway
    exact (signed.frame p outside).trans (congrArg (fun m : Arm64.Memory => m.cells p) transfer.memory)

theorem paired_sign_call {base : Address} (a b : Invocation base) {s t : State}
    (left : Cursor base a.cpu s CallSite.sign.start) (right : Cursor base b.cpu t CallSite.sign.start)
    (ctxA : Context base a.cpu s) (ctxB : Context base b.cpu t) (stack : a.cpu.sp = b.cpu.sp)
    (canonicalA : (readWords s.mem (yArea a.cpu).base).value < modulus)
    (canonicalB : (readWords t.mem (yArea b.cpu).base).value < modulus) :
    ∃ outA outB trace, trace.length ≤ 523 ∧
      LinkedExecution (imageAt base) s trace outA ∧ LinkedExecution (imageAt base) t trace outB ∧
      SignOutcome base a.cpu s outA ∧ SignOutcome base b.cpu t outB := by
  let p := signChild a left ctxA canonicalA
  let q := signChild b right ctxB canonicalB
  have ga := sign_geometry left
  have gb := sign_geometry right
  have ep := entered_effect .sign base s left.pc
  have eq := entered_effect .sign base t right.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 304#64) stack
  have same : Crypto.BlsFpSignBit.ARM64.StandardCall.SamePublic p q := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (entered .sign s).sp = (entered .sign t).sp
      rw [ep.stack, eq.stack, left.stack, right.stack, work]
    · change (Crypto.BlsFpSignBit.ARM64.StandardCall.inputRegion (entered .sign s)).base =
        (Crypto.BlsFpSignBit.ARM64.StandardCall.inputRegion (entered .sign t)).base
      rw [ga.source, gb.source, y_base, y_base, work]
    · change (Crypto.BlsFpSignBit.ARM64.StandardCall.outputRegion (entered .sign s)).base =
        (Crypto.BlsFpSignBit.ARM64.StandardCall.outputRegion (entered .sign t)).base
      rw [ga.destination, gb.destination, sign_base, sign_base, work]
    · change (entered .sign s).readReg64 .lr = (entered .sign t).readReg64 .lr
      rw [ep.link, eq.link]
  obtain ⟨outA, outB, tail, bound, bodyA, bodyB, resultA, resultB⟩ :=
    paired_sign_physical (entered .sign s) (entered .sign t) p q rfl rfl same
  have invokeA := invoke_segment .sign left.pc (ctxA.loaded .wrapper) left.live
  have invokeB := invoke_segment .sign right.pc (ctxB.loaded .wrapper) right.live
  rw [sign_observations base s left.pc, left.stack] at invokeA
  rw [sign_observations base t right.pc, right.stack, ← work] at invokeB
  refine ⟨outA, outB, _, ?_, invokeA.append (embed_sign bodyA), invokeB.append (embed_sign bodyB),
    outcome a left resultA, outcome b right resultB⟩
  rw [List.length_append, invoke_events_length]
  exact Nat.add_le_add_left bound 3

end Crypto.BlsG1Uncompress.ARM64
