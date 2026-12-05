import Proofs.BlsFp12MulLine.ARMChild

namespace Crypto.BlsFp12MulLine.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2)

inductive StagesTrace (base : Word) (initial : Arm64.State) :
    Arm64.State → List (Site × Nat) → List InstructionObservation → Prop where
  | nil (s : Arm64.State) : StagesTrace base initial s [] []
  | cons {s next : Arm64.State} {site : Site} {offset : Nat} {rest : List (Site × Nat)}
      {head nested tail : List InstructionObservation}
      (pointers : Pointers initial s) (i : Nat) (pc : s.pc = base + BitVec.ofNat 64 i)
      (certificate : checkStages i ((site, offset) :: rest) = true)
      (call : Dispatch base initial s site offset head)
      (child : ChildTrace base (entered site offset s) next site nested)
      (more : StagesTrace base initial next rest tail) :
      StagesTrace base initial s ((site, offset) :: rest) (head ++ (nested ++ tail))

structure StageResult (base : Word) (initial curr out : Arm64.State) (sites : List (Site × Nat))
    (events : List InstructionObservation) : Prop where
  path : LinkedExecution base curr events out
  trace : StagesTrace base initial curr sites events
  flow : Flow (layout initial) (sites.map Prod.fst) curr.mem out.mem
  pointers : Pointers initial out
  cursor : out.pc = base + 568#64
  live : out.status = .Running
  platform : out.readReg64 .x18 = curr.readReg64 .x18 ∧
    out.vregs = curr.vregs ∧ out.fpsr = curr.fpsr ∧ out.tpidrEl0 = curr.tpidrEl0
  outside : ∀ p, ¬(layout initial).child.Contains p → ¬(layout initial).workRegion.Contains p →
    ¬(layout initial).stateRegion.Contains p → out.mem.cells p = curr.mem.cells p

theorem output_work_or_state {l : Layout} (fit : l.Valid) (site : Site) (p : Word)
    (hit : (site.outputRegion l).Contains p) : l.workRegion.Contains p ∨ l.stateRegion.Contains p := by
  cases site with
  | fp2 d op =>
    have held := (Operand.writable d).inside fit p hit
    cases d with
    | accumulator _ => exact .inr held
    | scratch _ => exact .inl held
  | fp6 d op =>
    have held := d.inside fit p hit
    cases d with
    | accumulator _ => exact .inr held
    | scratch _ => exact .inl held

theorem stages_plan : stages.map Prod.fst = plan := rfl

theorem stages_initialized : checked [] (stages.map Prod.fst) = true :=
  stages_plan.symm ▸ checked_plan

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
theorem run_stages {base : Word} (c : Invocation base) (aligned : base.toNat % 4 = 0)
    (sites : List (Site × Nat)) (i : Nat) (curr : Arm64.State) (written : List Operand)
    (loaded : Loaded base curr) (ctx : Context base c.cpu curr)
    (pointers : Pointers c.cpu curr) (live : curr.status = .Running)
    (pc : curr.pc = base + BitVec.ofNat 64 i) (can : Canonical (layout c.cpu) curr.mem written)
    (bounds : siteBounds sites = true) (init : checked written (sites.map Prod.fst) = true)
    (certified : checkStages i sites = true) :
    ∃ out events, StageResult base c.cpu curr out sites events := by
  induction sites generalizing i curr written with
  | nil =>
    have atTail : i = 568 := beq_iff_eq.mp certified
    exact ⟨curr, [], .nil curr live, .nil _, .nil _, pointers, atTail ▸ pc, live,
      ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ => rfl⟩
  | cons pair rest ih =>
    rcases pair with ⟨site, offset⟩
    have body := certified
    simp only [checkStages, Bool.and_eq_true, beq_iff_eq] at body
    simp only [siteBounds, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at bounds
    simp only [List.map_cons, checked, Bool.and_eq_true] at init
    obtain ⟨callEvents, call⟩ := dispatch c loaded pointers live pc aligned bounds.1 certified
    let child := entered site offset curr
    have innerCtx : Context base c.cpu child :=
      ctx.advance c call.path (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) call.memory)
    have ready : ∀ a ∈ site.reads, (readFp2 child.mem (a.address (layout c.cpu))).canonical := by
      intro a present
      rw [call.memory]
      exact can a (List.all_eq_true.mp init.1 a present)
    obtain ⟨after, childEvents, childPath, result, childTrace⟩ :=
      child_execution c site (call.path.loaded loaded) innerCtx call.located ready
    have writtenHere : Step (layout c.cpu) site curr.mem after.mem := call.memory ▸ result.value
    have afterPtrs : Pointers c.cpu after :=
      ⟨result.accumulator.trans call.pointers.accumulator, result.line.trans call.pointers.line,
        result.stack.trans call.pointers.work⟩
    have afterPc : after.pc = base + BitVec.ofNat 64 (offset + 4) := result.returns.trans call.link
    obtain ⟨out, events, tail⟩ := ih (offset+4) after (site.writes ++ written)
      (childPath.loaded (call.path.loaded loaded)) (innerCtx.after_call c childPath result.value)
      afterPtrs result.live afterPc (writtenHere.canonical (layout_valid c) can) bounds.2 init.2 body.2
    refine ⟨out, callEvents ++ (childEvents ++ events), call.path.append (childPath.append tail.path),
      .cons pointers i pc certified call childTrace tail.trace, .cons writtenHere tail.flow,
      tail.pointers, tail.cursor, tail.live, ?_, ?_⟩
    · have frame := dispatch_frame site offset curr
      exact ⟨tail.platform.1.trans (result.x18.trans frame.1),
        tail.platform.2.1.trans (result.vectors.trans frame.2.1),
        tail.platform.2.2.1.trans (result.fpsr.trans frame.2.2.1),
        tail.platform.2.2.2.trans (result.threadPointer.trans frame.2.2.2)⟩
    · intro p childAway workAway stateAway
      apply (tail.outside p childAway workAway stateAway).trans
      exact writtenHere.frame p childAway (fun hit =>
        (output_work_or_state (layout_valid c) site p hit).elim workAway stateAway)

end Crypto.BlsFp12MulLine.ARM64
