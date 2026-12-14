import Proofs.BlsG2Double.X86Tail
import Proofs.BlsG2Double.X86PlanRun

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2Double.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.BlsG1Double (selectMemory)
open Crypto.X86_64 (byteView Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

structure Transcript {base : Val} (c : Invocation base) (out : Cpu) (events : List Event) : Prop where
  phases : ∃ s middle,
    StagesWalk c sites (captured c.cpu) middle s ∧ AtWrapper c s zeroOffset ∧ Emission c s ∧
    out = finished s ∧ events = wrapperEvents capture c.cpu ++ middle ++
      wrapperEvents zeroTest s ++ wrapperEvents select (tested s) ++ wrapperEvents release (emitted s)

structure SerialResult {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : pointValue (byteView out.mem) (layout c.cpu).destination =
    reference (readPoint (byteView c.cpu.mem) (layout c.cpu).source)
  caller : Returned c.cpu out out
  outside : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    out.mem.read p = c.cpu.mem.read p

theorem serial {base : Val} (c : Invocation base) :
    ∃ out events, Path c.cpu c.authority c.cpu events out ∧ Transcript c out events ∧ SerialResult c out := by
  obtain ⟨result,numeric,answer⟩ := has_output (layout c.cpu) (byteView c.cpu.mem) c.canonicalInput
  obtain ⟨cap,captureRun,_,rfl,ready,view⟩ := start c
  have plan : runPlan residue (inputValue (layout c.cpu) (byteView c.cpu.mem)) (fun _ => none)
      (sites.map Prod.fst) = some result := same_stages.symm ▸ numeric
  obtain ⟨s,middle,work,steps,atTail,visible,written⟩ :=
    run_plan c full_sites (fun _ h => h) ready view c.canonicalInput (by intro i n h; cases h) plan
  rw [same_stages] at written
  obtain ⟨zero,emit,zRun,_,rfl,writeRun,_,rfl,facts⟩ := emit_run c atTail
  have head : LinkedReplay (family c.cpu.rip) c.authority c.cpu (wrapperEvents capture c.cpu) (captured c.cpu) := by
    rw [c.pc]; exact captureRun
  obtain ⟨exit, returned, _, rfl, abi⟩ := exit_run c written facts
  have tail : LinkedReplay (family c.cpu.rip) c.authority s
      ((wrapperEvents zeroTest s ++ wrapperEvents select (tested s)) ++ wrapperEvents release (emitted s)) (finished s) := by
    rw [c.pc]
    exact (zRun.append writeRun).append returned
  have full := Path.localSegment head (work.append (Path.localSegment tail (Path.nil _)))
  have outMem : (finished s).mem = (emitted s).mem := abi.memory
  have value : pointValue (byteView (finished s).mem) (layout c.cpu).destination =
      reference (readPoint (byteView c.cpu.mem) (layout c.cpu).source) := by
    rw [outMem,facts.memory]
    exact output_value c.canonicalInput visible answer
  have outside (p : Val) (stack : ¬(stackRegion c.cpu).Contains p)
      (destination : ¬(pointRegion (layout c.cpu).destination).Contains p) :
      (finished s).mem.read p = c.cpu.mem.read p := by
    rw [outMem]
    exact emission_outside c written facts p stack destination
  exact ⟨_, _, by simpa only [List.append_nil, List.append_assoc] using full,
    ⟨s, middle, steps, atTail, facts, rfl, by simp only [List.append_nil, List.append_assoc]⟩,
    ⟨value, ⟨abi.pc, abi.stack, abi.saved, abi.live, abi.status, rfl⟩, outside⟩⟩

private theorem wrapper_count (code : List Instr) (s : Cpu) : (wrapperEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [wrapperEvents,List.length_cons,ih]

def leafCount : Callee → Nat
  | .add => BlsFp2AddStandard.X86_64.stepCount
  | .sub => BlsFp2SubStandard.X86_64.stepCount
  | .mul => BlsFp2MulStandard.X86_64.traceCount hasADX
  | .square => BlsFp2SquareStandard.X86_64.traceCount hasADX

private theorem leaf_count {a : Authority} {op : Callee} {s : Cpu} {events : List Event}
    (known : LeafTrace s a op events) : events.length = leafCount op := by
  cases known with
  | add _ _ r => exact r.event_count
  | sub _ _ r => exact r.event_count
  | mul _ _ observed => exact BlsFp2MulStandard.X86_64.call_length observed
  | square _ _ observed => exact BlsFp2SquareStandard.X86_64.call_length observed

def stageCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,_) :: rest => (arguments stage).length+1+leafCount (callee stage)+stageCount rest

private theorem stage_count {base : Val} {c : Invocation base} {plan : List (Stage × Nat)} {s out : Cpu}
    {events : List Event} (walk : StagesWalk c plan s events out) : events.length = stageCount plan := by
  induction walk with
  | nil => rfl
  | cons _ _ _ head _ ih =>
    obtain ⟨x,y,len,_,_,_,_,leaf,rfl⟩ := head.fragments
    simp only [stageCount,List.length_append,len,leaf_count leaf,ih]

def traceBound : Nat := capture.length + stageCount sites + zeroTest.length + select.length + release.length

theorem transcript_count {base : Val} {c : Invocation base} {out : Cpu} {events : List Event}
    (r : Transcript c out events) : events.length = traceBound := by
  obtain ⟨_,_,stages,_,_,_,rfl⟩ := r.phases
  simp only [traceBound, List.length_append, wrapper_count, stage_count stages]

end Crypto.BlsG2Double.X86_64
