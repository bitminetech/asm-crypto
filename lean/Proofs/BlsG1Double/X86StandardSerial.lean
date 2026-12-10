import Proofs.BlsG1Double.X86StandardTail

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG1Double.Standard.X86_64

open X86 Crypto.Baseline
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
  status : out.regs.get .rax = 0#64
  outside : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    out.mem.read p = c.cpu.mem.read p

private theorem standard_has_output (l : Layout) (m : Arm64.Memory)
    (canonical : ∀ i, inputValue l m i < Crypto.BlsFpNeg.modulus) :
    ∃ result, runPlan Operation.residue (inputValue l m) (fun _ => none) stages = some result ∧
      Crypto.BlsG1Double.output result = some (coordinates (arithmetic (decode (readPoint m l.source)))) := by
  have calculated := Crypto.BlsG1Double.Standard.residue_plan (decode (readPoint m l.source)) (fun _ => none)
  rw [native_inputs l m canonical] at calculated
  change (runPlan Operation.residue (inputValue l m) (fun _ => none) stages).bind Crypto.BlsG1Double.output = _ at calculated
  exact Option.bind_eq_some_iff.mp calculated

theorem serial {base : Val} (c : Invocation base) :
    ∃ out events, LinkedReplay (family base) c.authority c.cpu events out ∧ Transcript c out events ∧ SerialResult c out := by
  obtain ⟨result,numeric,answer⟩ := standard_has_output (layout c.cpu) (byteView c.cpu.mem) c.canonicalInput
  obtain ⟨cap,captureRun,_,rfl,ready,view⟩ := start c
  have plan : runPlan Operation.residue (inputValue (layout c.cpu) (byteView c.cpu.mem)) (fun _ => none)
      (sites.map Prod.fst) = some result := same_stages.symm ▸ numeric
  obtain ⟨s,middle,work,steps,atTail,visible,written⟩ :=
    run_plan c full_sites (fun _ h => h) ready view c.canonicalInput (by intro i n h; cases h) plan
  rw [same_stages] at written
  obtain ⟨zero,emit,zRun,_,rfl,writeRun,_,rfl,facts⟩ := emit_run c atTail
  have head := ((captureRun.append work).append zRun).append writeRun
  obtain ⟨exit,returned,_,rfl,abi,zero⟩ := exit_run c head written facts
  have outMem : (finished s).mem = (emitted s).mem := abi.memory
  have value : pointValue (byteView (finished s).mem) (layout c.cpu).destination =
      reference (readPoint (byteView c.cpu.mem) (layout c.cpu).source) := by
    rw [outMem,facts.memory]
    exact output_value c.canonicalInput visible answer
  have outside (p : Val) (stack : ¬(stackRegion c.cpu).Contains p)
      (destination : ¬(pointRegion (layout c.cpu).destination).Contains p) :
      (finished s).mem.read p = c.cpu.mem.read p := by
    rw [outMem,← Crypto.X86_64.byteView_read (emitted s).mem p,
      ← Crypto.X86_64.byteView_read c.cpu.mem p]
    have keep : (byteView (emitted s).mem).cells p = (byteView (captured c.cpu).mem).cells p := by
      rw [facts.memory,selectMemory]
      have store := writeWords_outside (byteView s.mem) (layout c.cpu).destination
        (BlsG1Double.selectWord (byteView s.mem) (layout c.cpu).source (computedBase (layout c.cpu))
          (inputValue (layout c.cpu) (byteView s.mem) 2 == 0)) 18 p (caller_outside_delta _ c.outputValid p destination)
      exact store.trans (written.outside (layout_valid c) p (fun h => stack (spill_inside c p h))
        (fun h => stack (work_inside c p h)))
    exact (Crypto.ARM64.Imported.read8_of_cell p keep).trans
      (by rw [Crypto.X86_64.byteView_read]; exact capture_outside c p (fun h => stack (saved_inside c p h)))
  exact ⟨_,_,head.append returned,⟨s,middle,steps,atTail,facts,rfl,rfl⟩,
    ⟨value,⟨abi.pc,abi.stack,abi.saved,abi.live,rfl⟩,zero,outside⟩⟩

private theorem wrapper_count (code : List Instr) (s : Cpu) : (wrapperEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [wrapperEvents,List.length_cons,ih]

private theorem leaf_count {base : Val} {c : Invocation base} {op : Operation} {s : Cpu} {events : List Event}
    (known : LeafReplay c op s events) : events.length = (leafCode op).length := by
  cases op with
  | add => exact known.native.event_count
  | sub => exact known.native.event_count
  | mul =>
    rw [known.native.2]
    have len (ops : List Instr) (q : Cpu) :
        (Crypto.BlsFpMul.X86_64.StandardCall.observe ops q).length = ops.length := by
      induction ops generalizing q with
      | nil => rfl
      | cons i tail ih => simp only [Crypto.BlsFpMul.X86_64.StandardCall.observe,List.length_cons,ih]
    exact len _ _

def stageCount : List (Stage × Nat) → Nat
  | [] => 0
  | (stage,_) :: rest => (arguments stage).length+1+(leafCode stage.operation).length+stageCount rest

private theorem stage_count {base : Val} {c : Invocation base} {plan : List (Stage × Nat)} {s out : Cpu}
    {events : List Event} (walk : StagesWalk c plan s events out) : events.length = stageCount plan := by
  induction walk with
  | nil => rfl
  | cons _ _ _ head _ ih =>
    obtain ⟨x,y,_,len,_,_,_,leaf,rfl⟩ := head.fragments
    simp only [stageCount,List.length_append,len,leaf_count leaf,ih]

def traceBound : Nat := capture.length + stageCount sites + zeroTest.length + select.length + release.length

theorem transcript_count {base : Val} {c : Invocation base} {out : Cpu} {events : List Event}
    (r : Transcript c out events) : events.length = traceBound := by
  obtain ⟨_,_,stages,_,_,_,rfl⟩ := r.phases
  simp only [traceBound, List.length_append, wrapper_count, stage_count stages]

end Crypto.BlsG1Double.Standard.X86_64
