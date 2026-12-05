import Proofs.BlsFp12Mul.ARMChild
import Proofs.BlsFp12Mul.Flow

namespace Crypto.BlsFp12Mul.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp6 fullRegion)

def writtenAfter (site : Site) (written : List (Fin 4)) : List (Fin 4) :=
  match site.output with
  | .scratch i => i :: written
  | .low => written

def checkedStages (written : List (Fin 4)) : List (Site × Nat) → Bool
  | [] => true
  | (site, _) :: tail =>
    decide (supportedSite site) &&
      ((Operation.firstArg site.operation).ready written) &&
      (Operation.secondArg site.operation).all (fun b => b.ready written) &&
      (match site.output with
        | .scratch _ => checkedStages (writtenAfter site written) tail
        | .low => tail.isEmpty)

theorem certified_stages : checkedStages [] stages = true := by decide +kernel

structure CanonicalMemory (l : Layout) (m : Arm64.Memory) (written : List (Fin 4)) : Prop where
  left : ∀ i, (readFp6 m (coefficientAt l.left i)).canonical
  right : ∀ i, (readFp6 m (coefficientAt l.right i)).canonical
  scratch : ∀ i ∈ written, (readFp6 m (workAt l i)).canonical

theorem CanonicalMemory.ready {l m written} (h : CanonicalMemory l m written) (a : Operand)
    (initialized : a.ready written = true) : (readFp6 m (a.address l)).canonical := by
  cases a with
  | left i => exact h.left i
  | right i => exact h.right i
  | scratch i => exact h.scratch i (List.contains_iff_mem.mp initialized)

theorem CanonicalMemory.advance {l m n written op i} (h : CanonicalMemory l m written) (v : l.Valid)
    (step : Step l ⟨.scratch i, op⟩ m n) : CanonicalMemory l n (i :: written) := by
  refine ⟨fun j => (step.scratch_left v j).symm ▸ h.left j,
    fun j => (step.scratch_right v j).symm ▸ h.right j, ?_⟩
  intro j ready
  by_cases same : i = j
  · subst j
    exact validated_output _ _ step.value
  · rw [step.scratch_kept v same]
    exact h.scratch j ((List.mem_cons.mp ready).resolve_left (Ne.symm same))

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
  cursor : out.pc = base + 184#64
  live : out.status = .Running
  platform : out.readReg64 .x18 = curr.readReg64 .x18 ∧
    out.vregs = curr.vregs ∧ out.fpsr = curr.fpsr ∧ out.tpidrEl0 = curr.tpidrEl0
  outside : ∀ p, ¬(layout initial).child.Contains p → ¬(workArea (layout initial)).Contains p →
    ¬(fullRegion (layout initial).result).Contains p → out.mem.cells p = curr.mem.cells p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem run_stages {base : Word} (c : Invocation base) (aligned : base.toNat % 4 = 0)
    (sites : List (Site × Nat)) (i : Nat) (curr : Arm64.State) (written : List (Fin 4))
    (loaded : Loaded base curr) (ctx : Context base c.cpu curr)
    (pointers : Pointers c.cpu curr) (live : curr.status = .Running)
    (pc : curr.pc = base + BitVec.ofNat 64 i) (can : CanonicalMemory (layout c.cpu) curr.mem written)
    (bounds : siteBounds sites = true) (init : checkedStages written sites = true)
    (certified : checkStages i sites = true) :
    ∃ out events, StageResult base c.cpu curr out sites events := by
  induction sites generalizing i curr written with
  | nil =>
    have atTail : i = 184 := beq_iff_eq.mp certified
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
      ⟨result.resultPointer.trans call.pointers.result, result.leftPointer.trans call.pointers.left,
        result.rightPointer.trans call.pointers.right, result.stack.trans call.pointers.work⟩
    have afterPc : after.pc = base + BitVec.ofNat 64 (offset + 4) := result.returns.trans call.link
    obtain ⟨out, events, tail⟩ :
        ∃ out events, StageResult base c.cpu after out rest events := by
      rcases site with ⟨output, op⟩
      cases output with
      | scratch j =>
        exact ih (offset+4) after (j :: written) (childPath.loaded (call.path.loaded loaded))
          (innerCtx.after_call c childPath result.value) afterPtrs result.live afterPc
          (can.advance (layout_valid c) writtenHere) bounds.2 init.2 body.2
      | low =>
        have restEmpty : rest = [] := List.isEmpty_iff.mp init.2
        subst rest
        have atTail : offset + 4 = 184 := beq_iff_eq.mp body.2
        exact ⟨after, [], .nil after result.live, .nil _, .nil _, afterPtrs, atTail ▸ afterPc,
          result.live, ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ _ => rfl⟩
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
      | low => exact resultAway
      | scratch j => exact fun h => workAway (Crypto.BlsFp12Mul.work_inside (layout_valid c) j p h)

end Crypto.BlsFp12Mul.ARM64
