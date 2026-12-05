import Proofs.BlsFp12Square.ARMChild
import Proofs.BlsFp12Square.Flow

namespace Crypto.BlsFp12Square.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp6 fullRegion)
open Crypto.BlsFp12Mul (whole coefficientAt coefficient_inside validated_output)

theorem certified_stages : checkedStages [] true stages = true := by decide +kernel

inductive StagesTrace (base : Word) (initial : Arm64.State) :
    Arm64.State → List (Site × Nat) → List InstructionObservation → Prop where
  | nil (s) : StagesTrace base initial s [] []
  | cons {s next : Arm64.State} {site : Site} {offset : Nat} {rest : List (Site × Nat)}
      {head nested tail : List InstructionObservation}
      (pointers : Pointers initial s) (i : Nat) (pc : s.pc = base + BitVec.ofNat 64 i)
      (certificate : checkStages i ((site, offset) :: rest) = true)
      (call : Dispatch base initial s site offset head)
      (child : ChildTrace base (entered site offset s) next site.operation nested)
      (more : StagesTrace base initial next rest tail) :
      StagesTrace base initial s ((site, offset) :: rest) (head ++ (nested ++ tail))

structure StageResult (base : Word) (initial curr out : Arm64.State) (sites : List (Site × Nat))
    (events : List InstructionObservation) : Prop where
  path : LinkedExecution base curr events out
  trace : StagesTrace base initial curr sites events
  flow : Flow (layout initial) (sites.map Prod.fst) curr.mem out.mem
  pointers : Pointers initial out
  cursor : out.pc = base + 176#64
  live : out.status = .Running
  platform : out.readReg64 .x18 = curr.readReg64 .x18 ∧
    out.vregs = curr.vregs ∧ out.fpsr = curr.fpsr ∧ out.tpidrEl0 = curr.tpidrEl0
  outside : ∀ p, ¬(layout initial).child.Contains p → ¬(workArea (layout initial)).Contains p →
    ¬(whole (layout initial).result).Contains p → out.mem.cells p = curr.mem.cells p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem run_stages {base : Word} (c : Invocation base) (aligned : base.toNat % 4 = 0)
    (sites : List (Site × Nat)) (i : Nat) (curr : Arm64.State) (written : List (Fin 3)) (inputLive : Bool)
    (loaded : Loaded base curr) (ctx : Context base c.cpu curr)
    (pointers : Pointers c.cpu curr) (live : curr.status = .Running)
    (pc : curr.pc = base + BitVec.ofNat 64 i) (can : CanonicalMemory (layout c.cpu) curr.mem written inputLive)
    (bounds : siteBounds sites = true) (init : checkedStages written inputLive sites = true)
    (certified : checkStages i sites = true) :
    ∃ out events, StageResult base c.cpu curr out sites events := by
  induction sites generalizing i curr written inputLive with
  | nil =>
    have atTail : i = 176 := beq_iff_eq.mp certified
    exact ⟨curr, [], .nil curr live, .nil _, .nil _, pointers, atTail ▸ pc, live,
      ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ => rfl⟩
  | cons pair rest ih =>
    rcases pair with ⟨site, offset⟩
    have body := certified
    simp only [checkStages, Bool.and_eq_true, beq_iff_eq] at body
    simp only [siteBounds, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at bounds
    simp only [checkedStages, Bool.and_eq_true, decide_eq_true_eq] at init
    obtain ⟨callEvents, call⟩ := dispatch c loaded pointers live pc aligned bounds.1 certified
    let child := entered site offset curr
    have innerCtx : Context base c.cpu child :=
      ctx.advance c call.path (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) call.memory)
    have ready : Ready (layout c.cpu) child.mem site.operation := by
      refine ⟨?_, ?_⟩
      · rw [call.memory]
        exact can.ready _ init.1.1.2
      · intro b selected
        rw [call.memory]
        apply can.ready
        simpa only [selected, Option.all_some] using init.1.2
    obtain ⟨after, childEvents, childPath, result, childTrace⟩ :=
      child_execution c site (call.path.loaded loaded) innerCtx call.located ready init.1.1.1
    have writtenHere : Step (layout c.cpu) site curr.mem after.mem := call.memory ▸ result.value
    have afterPtrs : Pointers c.cpu after :=
      ⟨result.resultPointer.trans call.pointers.result, result.leftPointer.trans call.pointers.input, result.stack.trans call.pointers.work⟩
    have afterPc : after.pc = base + BitVec.ofNat 64 (offset + 4) := result.returns.trans call.link
    obtain ⟨out, events, tail⟩ := ih (offset+4) after (writtenAfter site written) (readsInputAfter site inputLive)
      (childPath.loaded (call.path.loaded loaded)) (innerCtx.after_call c childPath result.value)
      afterPtrs result.live afterPc (can.advance (layout_valid c) writtenHere) bounds.2 init.2 body.2
    refine ⟨out, callEvents ++ (childEvents ++ events), call.path.append (childPath.append tail.path),
      .cons pointers i pc certified call childTrace tail.trace, .step writtenHere tail.flow,
      tail.pointers, tail.cursor, tail.live, ?_, ?_⟩
    · have frame := dispatch_frame site offset curr
      exact ⟨tail.platform.1.trans (result.x18.trans frame.1),
        tail.platform.2.1.trans (result.vectors.trans frame.2.1),
        tail.platform.2.2.1.trans (result.fpsr.trans frame.2.2.1),
        tail.platform.2.2.2.trans (result.threadPointer.trans frame.2.2.2)⟩
    · intro p childAway workAway resultAway
      apply (tail.outside p childAway workAway resultAway).trans
      apply writtenHere.frame p childAway
      rcases site with ⟨dest, op⟩
      cases dest with
      | result j => exact fun h => resultAway (coefficient_inside c.resultValid j p h)
      | scratch j => exact fun h => workAway (Crypto.BlsFp12Square.work_inside (layout_valid c) j p h)

end Crypto.BlsFp12Square.ARM64
