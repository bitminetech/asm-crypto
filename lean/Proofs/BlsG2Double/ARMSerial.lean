import Proofs.BlsG2Double.ARMReturn
import Proofs.BlsFp2AddStandard.ARMEqual
import Proofs.BlsFp2SubStandard.ARMEqual
import Proofs.BlsFp2SquareStandard.ARMEqual
import Proofs.BlsFp2Square.ARMEqual

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2Double.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (selectMemory)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

structure Transcript (base : Word) (initial out : Arm64.State) (trace : List InstructionObservation) : Prop where
  fragments : ∃ t cap middle test setup write exit,
    Replay (Image.wrapper.program base) initial capture cap (captured initial) ∧
    StagesReplay base initial sites (captured initial) middle t ∧ AtWrapper base initial t 340 ∧
    PlanExecution (layout initial) stages (captured initial).mem t.mem ∧
    Replay (Image.wrapper.program base) t zeroTest test (tested t) ∧
    Replay (Image.wrapper.program base) (tested t) selectArgs setup (atSelect t) ∧
    SelectionRoute base (atSelect t) 18 write ∧
    Replay (Image.wrapper.program base) (emitted t) release exit out ∧
    trace = cap ++ middle ++ (test ++ setup ++ write) ++ exit

structure SerialResult {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : pointValue out.mem (layout c.cpu).destination = reference (readPoint c.cpu.mem (layout c.cpu).source)
  caller : ReturnFacts c.cpu out
  exterior : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

theorem serial {base : Word} (c : Invocation base) (baseAligned : base.toNat % 4 = 0) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ Transcript base c.cpu out events ∧ SerialResult c out := by
  obtain ⟨result, numeric, output⟩ := has_output (layout c.cpu) c.cpu.mem c.canonical
  obtain ⟨cap, capturedPath, start, inside⟩ := capture_run c
  have input : View (layout c.cpu) (captured c.cpu).mem (inputValue (layout c.cpu) c.cpu.mem)
      (fun _ => none) := ⟨capture_keeps_inputs c, by intro i n h; cases h⟩
  have calculated : runPlan residue (inputValue (layout c.cpu) c.cpu.mem) (fun _ => none)
      (sites.map Prod.fst) = some result := exact_plan.symm ▸ numeric
  obtain ⟨t, middle, ops, stagesRun, atTail, displayed, writes⟩ :=
    run_plan c baseAligned exact_sites inside input c.canonical (by intro i n h; cases h) calculated
  rw [exact_plan] at writes
  obtain ⟨tail, emissionRun, ready, test, setup, write, testedRun, setupRun, writeRun, rfl⟩ :=
    emission_path c atTail
  obtain ⟨exit, restoredRun, restored⟩ := return_path c atTail writes ready
  have returned := returned c atTail writes
  have emittedFacts := emission c atTail
  have outside (p : Word) (stack : ¬(stackRegion c.cpu).Contains p)
      (destination : ¬(pointRegion (layout c.cpu).destination).Contains p) :
      (finished t).mem.cells p = c.cpu.mem.cells p := by
    rw [returned.2, emittedFacts.memory, selectMemory]
    have untouched := writeWords_outside t.mem (layout c.cpu).destination
      (BlsG1Double.selectWord t.mem (layout c.cpu).source (computedBase (layout c.cpu))
        (zeroPair (inputValue (layout c.cpu) t.mem 2))) 36 p (caller_outside_delta _ c.outputValid p destination)
    have uses := writes.outside (layout_valid c) p (fun h => stack (spill_inside c p h))
      (fun h => stack (work_inside c p h))
    exact untouched.trans (uses.trans (capture_outside c p (fun h => stack (saved_inside c p h))))
  have value : pointValue (finished t).mem (layout c.cpu).destination =
      reference (readPoint c.cpu.mem (layout c.cpu).source) := by
    rw [returned.2, emittedFacts.memory]
    exact output_value c.canonical displayed output
  exact ⟨_, _, ((start.append ops).append emissionRun).append restored,
    ⟨_, _, _, _, _, _, _, capturedPath, stagesRun, atTail, writes, testedRun, setupRun, writeRun, restoredRun, rfl⟩,
    ⟨value, returned.1, outside⟩⟩

def childCount : Callee → Nat
  | .add => BlsFp2AddStandard.ARM64.stepCount
  | .sub => BlsFp2SubStandard.ARM64.stepCount
  | .mul => Mul.code.length
  | .square => BlsFp2SquareStandard.ARM64.stepCount

theorem child_count {base : Word} {s t : Arm64.State} {op : Callee} {events : List InstructionObservation}
    (path : ChildTrace base s t op events) : events.length = childCount op := by
  cases path with
  | add _ _ run => exact run.count
  | sub _ _ run => exact run.count
  | mul run => exact run.event_count
  | square _ _ run => exact BlsFp2SquareStandard.ARM64.call_length run

def eventCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage, _) :: rest => (arguments stage).length + 1 + childCount (callee stage) + eventCount rest

theorem stage_count {base : Word} {initial s t : Arm64.State} {plan : List (Stage × Nat)}
    {trace : List InstructionObservation}
    (r : StagesReplay base initial plan s trace t) : trace.length = eventCount plan := by
  induction r with
  | nil => rfl
  | cons _ _ piece _ ih =>
    obtain ⟨_, _, a, b, rfl⟩ := piece.fragments
    simp only [List.length_append, List.length_singleton, a.event_count, child_count b, ih, eventCount]

def stepsBound : Nat := capture.length + eventCount sites +
  (zeroTest.length + selectArgs.length + 7 * 18) + release.length

theorem transcript_count {base : Word} {s t : Arm64.State} {trace : List InstructionObservation}
    (r : Transcript base s t trace) : trace.length = stepsBound := by
  obtain ⟨_, _, _, _, _, _, _, h, mid, _, _, za, zb, select, exit, rfl⟩ := r.fragments
  simp only [stepsBound, List.length_append, h.event_count, stage_count mid,
    za.event_count, zb.event_count, selection_count select, exit.event_count]

end Crypto.BlsG2Double.ARM64
