import Proofs.BlsG1Double.ARMStandardReturn
import Proofs.BlsG1Double.ARMStandardStageTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1Double.Standard.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

structure Transcript (base : Word) (initial out : Arm64.State) (trace : List InstructionObservation) : Prop where
  fragments : ∃ t cap middle test setup write exit,
    Replay (Image.wrapper.program base) initial capture cap (captured initial) ∧
    StagesReplay base initial sites (captured initial) middle t ∧ AtWrapper base initial t 376 ∧
    PlanExecution (layout initial) stages (captured initial).mem t.mem ∧
    Replay (Image.wrapper.program base) t zeroTest test (tested t) ∧
    Replay (Image.wrapper.program base) (tested t) selectArgs setup (atSelect t) ∧
    Replay (Image.wrapper.program base) (atSelect t) select write (emitted t) ∧
    Replay (Image.wrapper.program base) (emitted t) release exit out ∧
    trace = cap ++ middle ++ (test ++ setup ++ write) ++ exit

structure SerialResult {base : Word} (c : Invocation base) (out : Arm64.State) : Prop where
  value : pointValue out.mem (layout c.cpu).destination = reference (readPoint c.cpu.mem (layout c.cpu).source)
  caller : ReturnFacts c.cpu out
  status : out.readReg64 .x0 = 0#64
  exterior : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem standard_has_output (l : Layout) (m : Arm64.Memory) (canonical : ∀ i, inputValue l m i < Crypto.BlsFpNeg.modulus) :
    ∃ result, runPlan Operation.residue (inputValue l m) (fun _ => none) stages = some result ∧
      Crypto.BlsG1Double.output result = some (coordinates (arithmetic (decode (readPoint m l.source)))) := by
  have calculated := Crypto.BlsG1Double.Standard.residue_plan (decode (readPoint m l.source)) (fun _ => none)
  rw [native_inputs l m canonical] at calculated
  change (runPlan Operation.residue (inputValue l m) (fun _ => none) stages).bind Crypto.BlsG1Double.output = _ at calculated
  exact Option.bind_eq_some_iff.mp calculated

theorem serial {base : Word} (c : Invocation base) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ Transcript base c.cpu out events ∧ SerialResult c out := by
  obtain ⟨result, numeric, output⟩ := standard_has_output (layout c.cpu) c.cpu.mem c.canonical
  obtain ⟨cap, capturedPath, start, inside⟩ := capture_run c
  have input : View (layout c.cpu) (captured c.cpu).mem (inputValue (layout c.cpu) c.cpu.mem)
      (fun _ => none) := ⟨capture_keeps_inputs c, by intro i n h; cases h⟩
  have calculated : runPlan Operation.residue (inputValue (layout c.cpu) c.cpu.mem) (fun _ => none)
      (sites.map Prod.fst) = some result := exact_plan.symm ▸ numeric
  obtain ⟨t, middle, ops, stagesRun, atTail, displayed, writes⟩ :=
    run_plan c exact_sites inside input c.canonical (by intro i n h; cases h) calculated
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
        (inputValue (layout c.cpu) t.mem 2 == 0)) 18 p (caller_outside_delta _ c.outputValid p destination)
    have uses := writes.outside (layout_valid c) p (fun h => stack (spill_inside c p h))
      (fun h => stack (work_inside c p h))
    exact untouched.trans (uses.trans (capture_outside c p (fun h => stack (saved_inside c p h))))
  have value : pointValue (finished t).mem (layout c.cpu).destination =
      reference (readPoint c.cpu.mem (layout c.cpu).source) := by
    rw [returned.2, emittedFacts.memory]
    exact output_value c.canonical displayed output
  have zeroAtTail : t.readReg64 .x0 = 0#64 := stagesRun.ends_zero (by decide +kernel)
  have preserveStatus : (finished t).readReg64 .x0 = t.readReg64 .x0 := by
    have frame := Crypto.AES128CTR.ARM64.decoded_register_frame (fun n => n == 0)
      (zeroTest ++ selectArgs ++ select ++ release) t (by decide +kernel)
    have saved := frame.regs (0#5) (by decide)
    simpa only [finished, emitted, atSelect, tested, Crypto.Poly1305.ARM64.run_append] using saved
  exact ⟨_, _, ((start.append ops).append emissionRun).append restored,
    ⟨_, _, _, _, _, _, _, capturedPath, stagesRun, atTail, writes, testedRun, setupRun, writeRun, restoredRun, rfl⟩,
    ⟨value, returned.1, preserveStatus.trans zeroAtTail, outside⟩⟩

def eventCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage, _) :: rest => (arguments stage).length + 1 + (childCode stage.operation).length + eventCount rest

theorem stage_count {base : Word} {initial s t : Arm64.State} {plan : List (Stage × Nat)}
    {trace : List InstructionObservation}
    (r : StagesReplay base initial plan s trace t) : trace.length = eventCount plan := by
  induction r with
  | nil => rfl
  | cons _ _ piece _ ih =>
    obtain ⟨_, _, a, b, rfl⟩ := piece.fragments
    simp only [List.length_append, List.length_singleton, a.event_count, b.event_count, ih, eventCount]

def stepsBound : Nat := capture.length + eventCount sites +
  (zeroTest.length + selectArgs.length + select.length) + release.length

theorem transcript_count {base : Word} {s t : Arm64.State} {trace : List InstructionObservation}
    (r : Transcript base s t trace) : trace.length = stepsBound := by
  obtain ⟨_, _, _, _, _, _, _, h, mid, _, _, za, zb, select, exit, rfl⟩ := r.fragments
  simp only [stepsBound, List.length_append, h.event_count, stage_count mid,
    za.event_count, zb.event_count, select.event_count, exit.event_count]

end Crypto.BlsG1Double.Standard.ARM64
