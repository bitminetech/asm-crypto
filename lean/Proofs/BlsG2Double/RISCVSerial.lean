import Proofs.BlsG2Double.RISCVReturn
import Proofs.BlsG2Double.RISCVPlanRun
import Proofs.BlsFp2MulStandard.RISCVEqual
import Proofs.BlsFp2SquareStandard.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG2Double.RISCV64

open Crypto.BlsG1Double (selectMemory selectWord)
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

attribute [local irreducible] Crypto.Poly1305.RISCV64.execute

structure Transcript {base : Addr} (c : Invocation base) (out : CPU) (events : List (List Access)) : Prop where
  phases : ∃ s middle,
    StagesWalk c sites (captured c.cpu) middle s ∧ AtWrapper c.cpu s 220 ∧
    Emission c s ∧ out = finished s ∧ events = observations (aesOps capture) c.cpu ++ middle ++
      (observations (aesOps testArgs) s ++ loopEvents testCycle (scanStart s) 12 ++
       observations (aesOps selectArgs) (scanned s) ++ loopEvents selectCycle (selectionStart s) 36) ++
      observations (aesOps release) (emitted s)

structure SerialResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : pointValue out.mem (layout c.cpu).destination = reference (readPoint c.cpu.mem (layout c.cpu).source)
  caller : ReturnFacts c.cpu out
  frame : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

theorem serial {base : Addr} (c : Invocation base) :
    ∃ out trace, Path c.cpu c.cpu trace out ∧ Transcript c out trace ∧ SerialResult c out := by
  obtain ⟨result,numeric,answer⟩ := has_output (layout c.cpu) c.cpu.mem c.canonical
  obtain ⟨head,ready,view⟩ := capture_path c
  have plan : runPlan residue (inputValue (layout c.cpu) c.cpu.mem) (fun _ => none)
      (sites.map Prod.fst) = some result := exact_plan.symm ▸ numeric
  obtain ⟨s,middle,work,steps,atTail,visible,written⟩ :=
    run_plan c exact_sites (fun _ h => h) ready view c.canonical (by intro i n h; cases h) plan
  rw [exact_plan] at written
  have prior := head.append work
  have finish := emission c atTail (fun a h => prior.keeps_grant a h)
  have completed := prior.append finish.path
  have kept (p : Addr) (inside : (savedArea c.cpu).Contains p) :
      (emitted s).mem.cells p = (savedMemory c.cpu).cells p := by
    have noOutput := fun h => c.stackOutput p ⟨saved_inside c p inside,h⟩
    rw [finish.memory,selectMemory,← capture_memory]
    have store := writeWords_outside s.mem (layout c.cpu).destination
      (selectWord s.mem (layout c.cpu).source (computedBase (layout c.cpu))
        (zeroPair (inputValue (layout c.cpu) s.mem 2))) 36 p (caller_outside_delta _ c.outputValid p noOutput)
    exact store.trans (written.outside (layout_valid c) p
      (fun h => saved_away_spill c p ⟨inside,h⟩) (fun h => saved_away_work c p ⟨inside,h⟩))
  obtain ⟨caller,unchanged⟩ := return_facts c finish.sp kept
    (fun i stable => (emitted_retains s i stable).trans (atTail.retained i stable))
  have memory : (finished s).mem = (emitted s).mem := unchanged
  have releasePath := fragment_path finish.placed finish.pc wrapper_sites.2.2.2.2.2
    (return_grants c finish.sp (fun a h => completed.keeps_grant a h))
  have whole := completed.append releasePath
  have frame := (whole.frame c.permissions).2
  have outside (p : Addr) (stack : ¬(stackRegion c.cpu).Contains p)
      (destination : ¬(pointRegion (layout c.cpu).destination).Contains p) :
      (finished s).mem.cells p = c.cpu.mem.cells p := by
    exact frame p (fun area => area.elim destination stack)
  have value : pointValue (finished s).mem (layout c.cpu).destination =
      reference (readPoint c.cpu.mem (layout c.cpu).source) := by
    rw [memory,finish.memory]
    exact output_value c.canonical visible answer
  exact ⟨_,_,whole,⟨s,middle,steps,atTail,finish,rfl,rfl⟩,⟨value,caller,outside⟩⟩

def childCount : Callee → Nat
  | .add => BlsFp2AddStandard.RISCV64.stepCount
  | .sub => BlsFp2SubStandard.RISCV64.stepCount
  | .mul => BlsFp2MulStandard.RISCV64.traceCount
  | .square => BlsFp2SquareStandard.RISCV64.traceCount

theorem leaf_count (s : CPU) (stage : Stage) :
    (leafEvents s stage).length = childCount (callee stage) := by
  cases tag : callee stage with
  | add => simpa only [leafEvents, tag, childCount] using BlsFp2AddStandard.RISCV64.trace_size s
  | sub => simpa only [leafEvents, tag, childCount] using BlsFp2SubStandard.RISCV64.trace_size s
  | mul => simpa only [leafEvents, tag, childCount] using
      (BlsFp2MulStandard.RISCV64.trace_count (BlsFp6Mul.RISCV64.view (BlsFp2MulStandard.RISCV64.parameters s) s))
  | square => simpa only [leafEvents, tag, childCount] using
      (BlsFp2SquareStandard.RISCV64.trace_count (BlsFp6Mul.RISCV64.view (BlsFp2SquareStandard.RISCV64.parameters s) s))

def stageCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,off) :: rest => (transfer stage off).length + childCount (callee stage) + stageCount rest

theorem stage_count {base : Addr} {c : Invocation base} {plan : List (Stage × Nat)} {s t : CPU}
    {trace : List (List Access)} (walk : StagesWalk c plan s trace t) :
    trace.length = stageCount plan := by
  induction walk with
  | nil => rfl
  | cons _ step _ ih =>
    simp only [List.length_append, step.trace, observations_length, leaf_count, stageCount, ih]

theorem loop_count (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) (n : Nat) :
    (loopEvents ops s n).length = n*ops.length := by
  induction n with
  | zero => simp [loopEvents]
  | succ n ih => simp only [loopEvents, List.length_append, observations_length, ih, aesOps,
      List.length_map, Nat.succ_mul]

def traceBound : Nat := capture.length+stageCount sites+
  (testArgs.length+12*testCycle.length+selectArgs.length+36*selectCycle.length)+release.length

theorem transcript_count {base : Addr} {c : Invocation base} {out : CPU} {events : List (List Access)}
    (r : Transcript c out events) : events.length = traceBound := by
  obtain ⟨s,middle,steps,_,_,_,rfl⟩ := r.phases
  simp only [traceBound, List.length_append, observations_length, aesOps, List.length_map, stage_count steps, loop_count]

end Crypto.BlsG2Double.RISCV64
