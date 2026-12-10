import Proofs.BlsG1Uncompress.ARMProduct

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view_reg)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)

private theorem product_context {base : Address} (site : ProductSite) (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s site.call.start) (ctx : Context base c.cpu s) :
    Context base c.cpu (entered site.call s) := by
  have transfer := entered_effect site.call base s cur.pc
  have invoke := invoke_segment site.call cur.pc (ctx.loaded .wrapper) cur.live
  exact ctx.advance invoke (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) transfer.memory)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) transfer.memory)

private noncomputable def productChild {base : Address} (site : ProductSite) (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s site.call.start) (ctx : Context base c.cpu s)
    (canonical : (readWords s.mem (xArea c.cpu).base).value < modulus) :
    Crypto.BlsFpMul.ARM64.StandardCall.Invocation (mulAt base) := by
  have transfer := entered_effect site.call base s cur.pc
  have geometry := product_geometry site cur.pc cur.stack
  have canonicalEntry : (readWords (entered site.call s).mem (xArea c.cpu).base).value < modulus := by
    rw [transfer.memory]
    exact canonical
  exact productInvocationAt site c (entered site.call s) geometry (product_context site c cur ctx)
    (transfer.live.trans cur.live) (site.target cur) (transfer.stack.trans cur.stack) transfer.link canonicalEntry

private theorem outcome {base : Address} (site : ProductSite) (c : Invocation base) {s out : State}
    (cur : Cursor base c.cpu s site.call.start)
    (result : ProductPhysical base (entered site.call s) out) : ProductOutcome site base c.cpu s out := by
  let entry := entered site.call s
  have transfer := entered_effect site.call base s cur.pc
  have geometry := product_geometry site cur.pc cur.stack
  have next : Cursor base c.cpu out (site.call.offset + 4) :=
    ⟨result.returns.trans transfer.link, result.stack.trans (transfer.stack.trans cur.stack),
      (result.saved 19 (by decide)).trans (transfer.input.trans cur.inputPointer),
      (result.saved 20 (by decide)).trans (transfer.output.trans cur.outputPointer),
      (result.saved 21 (by decide)).trans (transfer.header.trans cur.header), result.live⟩
  refine ⟨next, ?_, ?_⟩
  · have val := result.output
    rw [show entry.readReg64 .x2 = (site.destination c.cpu).base from congrArg Region.base geometry.output,
        show entry.readReg64 .x0 = (site.left c.cpu).base from congrArg Region.base geometry.left,
        show entry.readReg64 .x1 = (xArea c.cpu).base from congrArg Region.base geometry.right,
        transfer.memory] at val
    exact val
  · intro p spillAway resultAway
    have outside : ¬(Crypto.BlsFpMul.ARM64.StandardCall.mulScope (mulAt base) entry).exclusive p := by
      change ¬((Crypto.BlsFpMul.ARM64.StandardCall.fieldRegion (entry.readReg64 .x2)).Contains p ∨
        (Crypto.BlsFpMul.ARM64.StandardCall.stackRegion entry).Contains p)
      rw [geometry.output, geometry.frame]
      exact fun h => h.elim resultAway spillAway
    exact (result.frame p outside).trans (congrArg (fun m : Arm64.Memory => m.cells p) transfer.memory)

theorem paired_product_call {base : Address} (site : ProductSite) (a b : Invocation base) {s t : State}
    (left : Cursor base a.cpu s site.call.start) (right : Cursor base b.cpu t site.call.start)
    (ctxA : Context base a.cpu s) (ctxB : Context base b.cpu t) (stack : a.cpu.sp = b.cpu.sp)
    (canonicalA : (readWords s.mem (xArea a.cpu).base).value < modulus)
    (canonicalB : (readWords t.mem (xArea b.cpu).base).value < modulus) :
    ∃ outA outB trace, trace.length = 460 ∧
      LinkedExecution (imageAt base) s trace outA ∧ LinkedExecution (imageAt base) t trace outB ∧
      ProductOutcome site base a.cpu s outA ∧ ProductOutcome site base b.cpu t outB := by
  let p := productChild site a left ctxA canonicalA
  let q := productChild site b right ctxB canonicalB
  have ga := product_geometry site left.pc left.stack
  have gb := product_geometry site right.pc right.stack
  have ep := entered_effect site.call base s left.pc
  have eq := entered_effect site.call base t right.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 304#64) stack
  have same : Crypto.AES128CTR.ARM64.PublicRegisters (Crypto.BlsFpMul.ARM64.StandardTrace.publicArgs .entry) p.cpu q.cpu := by
    refine ⟨?_, ?_, ?_⟩
    · change (entered site.call s).pc = (entered site.call t).pc
      rw [site.target left, site.target right]
    · change (entered site.call s).sp = (entered site.call t).sp
      rw [ep.stack, eq.stack, left.stack, right.stack, work]
    · intro r member
      simp only [Crypto.BlsFpMul.ARM64.StandardTrace.publicArgs, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with h | h | h | h <;> subst r
      · change (entered site.call s).readReg64 .x0 = (entered site.call t).readReg64 .x0
        rw [ep.first, eq.first]
        cases site <;> simp [ProductSite.call, CallSite.first, left.stack, right.stack, work]
      · change (entered site.call s).readReg64 .x1 = (entered site.call t).readReg64 .x1
        rw [ep.second, eq.second]
        cases site <;> simp [ProductSite.call, CallSite.second, left.stack, right.stack, work]
      · change (entered site.call s).readReg64 .x2 = (entered site.call t).readReg64 .x2
        rw [ep.third, eq.third]
        cases site <;> simp [ProductSite.call, CallSite.third, left.stack, right.stack, work]
      · change (entered site.call s).readReg64 .lr = (entered site.call t).readReg64 .lr
        rw [ep.link, eq.link]
  obtain ⟨outA, outB, tail, count, bodyA, bodyB, resultA, resultB⟩ :=
    paired_product_physical (entered site.call s) (entered site.call t) p q rfl rfl same
  have invokeA := invoke_segment site.call left.pc (ctxA.loaded .wrapper) left.live
  have invokeB := invoke_segment site.call right.pc (ctxB.loaded .wrapper) right.live
  have obsA : invokeEvents site.call s = invokeEventsAt site.call base s.sp := by
    cases site
    · exact square_observations base s left.pc
    · exact cube_observations base s left.pc
  have obsB : invokeEvents site.call t = invokeEventsAt site.call base t.sp := by
    cases site
    · exact square_observations base t right.pc
    · exact cube_observations base t right.pc
  rw [obsA, left.stack] at invokeA
  rw [obsB, right.stack, ← work] at invokeB
  refine ⟨outA, outB, _, ?_, invokeA.append bodyA, invokeB.append bodyB,
    outcome site a left resultA, outcome site b right resultB⟩
  rw [List.length_append, invoke_events_length, count]
  cases site <;> rfl

end Crypto.BlsG1Uncompress.ARM64
