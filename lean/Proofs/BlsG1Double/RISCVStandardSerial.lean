import Proofs.BlsG1Double.RISCVStandardReturn

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG1Double.Standard.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)

attribute [local irreducible] Crypto.Poly1305.RISCV64.execute

structure Transcript {base : Addr} (c : Invocation base) (out : CPU) (events : List (List Access)) : Prop where
  phases : ∃ s middle,
    StagesWalk c.cpu sites (captured c.cpu) middle s ∧ AtWrapper c.cpu s 272 ∧
    Emission c s ∧ out = finished s ∧ events = observations (aesOps capture) c.cpu ++ middle ++
      (observations (aesOps testArgs) s ++ loopEvents testCycle (scanStart s) 6 ++
       observations (aesOps selectArgs) (scanned s) ++ loopEvents selectCycle (selectionStart s) 18) ++
      observations (aesOps release) (emitted s)

structure SerialResult {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  value : pointValue out.mem (layout c.cpu).destination = reference (readPoint c.cpu.mem (layout c.cpu).source)
  caller : ReturnFacts c.cpu out
  status : out.reg 10 = 0
  frame : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem standard_has_output (l : Layout) (m : Crypto.RISCV64.Memory) (canonical : ∀ i, inputValue l m i < Crypto.BlsFpNeg.modulus) :
    ∃ result, runPlan Operation.residue (inputValue l m) (fun _ => none) stages = some result ∧
      Crypto.BlsG1Double.output result = some (coordinates (arithmetic (decode (readPoint m l.source)))) := by
  have calculated := Crypto.BlsG1Double.Standard.residue_plan (decode (readPoint m l.source)) (fun _ => none)
  rw [native_inputs l m canonical] at calculated
  change (runPlan Operation.residue (inputValue l m) (fun _ => none) stages).bind Crypto.BlsG1Double.output = _ at calculated
  exact Option.bind_eq_some_iff.mp calculated

theorem serial {base : Addr} (c : Invocation base) :
    ∃ out trace, Path c.cpu c.cpu trace out ∧ Transcript c out trace ∧ SerialResult c out := by
  obtain ⟨result,numeric,answer⟩ := standard_has_output (layout c.cpu) c.cpu.mem c.canonical
  obtain ⟨head,ready,view⟩ := capture_path c
  have plan : runPlan Operation.residue (inputValue (layout c.cpu) c.cpu.mem) (fun _ => none)
      (sites.map Prod.fst) = some result := exact_plan.symm ▸ numeric
  obtain ⟨s,middle,work,steps,atTail,visible,written⟩ :=
    run_plan c exact_sites (by decide +kernel) ready view c.canonical (by intro i n h; cases h) plan
  rw [exact_plan] at written
  have prior := head.append work
  have finish := emission c atTail (fun a h => prior.keeps_grant a h)
  have completed := prior.append finish.path
  have kept (p : Addr) (inside : (savedArea c.cpu).Contains p) :
      (emitted s).mem.cells p = (savedMemory c.cpu).cells p := by
    have noOutput := fun h => c.stackOutput p ⟨saved_inside c p inside,h⟩
    rw [finish.memory,selectMemory,← capture_memory]
    have store := writeWords_outside s.mem (layout c.cpu).destination
      (BlsG1Double.selectWord s.mem (layout c.cpu).source (computedBase (layout c.cpu))
        (inputValue (layout c.cpu) s.mem 2 == 0)) 18 p (caller_outside_delta _ c.outputValid p noOutput)
    exact store.trans (written.outside (layout_valid c) p
      (fun h => saved_away_spill c p ⟨inside,h⟩) (fun h => saved_away_work c p ⟨inside,h⟩))
  obtain ⟨caller,unchanged,zero⟩ := return_facts c finish.sp kept
  have memory : (finished s).mem = (emitted s).mem := unchanged
  have releasePath := fragment_path finish.placed finish.pc wrapper_sites.2.2.2.2.2
    (return_grants c finish.sp (fun a h => completed.keeps_grant a h))
  have outside (p : Addr) (stack : ¬(stackRegion c.cpu).Contains p)
      (destination : ¬(pointRegion (layout c.cpu).destination).Contains p) :
      (finished s).mem.cells p = c.cpu.mem.cells p := by
    rw [memory,finish.memory,selectMemory]
    have store := writeWords_outside s.mem (layout c.cpu).destination
      (BlsG1Double.selectWord s.mem (layout c.cpu).source (computedBase (layout c.cpu))
        (inputValue (layout c.cpu) s.mem 2 == 0)) 18 p (caller_outside_delta _ c.outputValid p destination)
    exact store.trans ((written.outside (layout_valid c) p
      (fun h => stack (spill_inside c p h))
      (fun h => stack (by
        rw [work_slice] at h
        exact Crypto.BlsFp12Conjugate.slice_inside _ 80 480 c.stackValid
          (by change 560 ≤ 672; decide) (by decide) _ h))).trans
      (capture_outside c p (fun h => stack (saved_inside c p h))))
  have value : pointValue (finished s).mem (layout c.cpu).destination =
      reference (readPoint c.cpu.mem (layout c.cpu).source) := by
    rw [memory,finish.memory]
    exact output_value c.canonical visible answer
  exact ⟨_,_,completed.append releasePath,⟨s,middle,steps,atTail,finish,rfl,rfl⟩,⟨value,caller,zero,outside⟩⟩

def stageCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,off) :: rest => (transfer stage off).length+(leafCode stage.operation).length+stageCount rest

theorem stage_count {base : Addr} {c : Invocation base} {plan : List (Stage × Nat)} {s t : CPU}
    {trace : List (List Access)} (walk : StagesWalk c.cpu plan s trace t) :
    trace.length = stageCount plan := by
  induction walk with
  | nil => rfl
  | cons _ _ _ ih =>
    simp only [List.length_append, siteEvents, observations_length, stageCount, ih]

theorem loop_count (ops : List Crypto.Poly1305.RISCV64.Op) (s : CPU) (n : Nat) :
    (loopEvents ops s n).length = n*ops.length := by
  induction n with
  | zero => simp [loopEvents]
  | succ n ih => simp only [loopEvents, List.length_append, observations_length, ih, aesOps,
      List.length_map, Nat.succ_mul]

def traceBound : Nat := capture.length+stageCount sites+
  (testArgs.length+6*testCycle.length+selectArgs.length+18*selectCycle.length)+release.length

theorem transcript_count {base : Addr} {c : Invocation base} {out : CPU} {events : List (List Access)}
    (r : Transcript c out events) : events.length = traceBound := by
  obtain ⟨s,middle,steps,_,_,_,rfl⟩ := r.phases
  simp only [traceBound, List.length_append, observations_length, aesOps, List.length_map, stage_count steps, loop_count]

end Crypto.BlsG1Double.Standard.RISCV64
