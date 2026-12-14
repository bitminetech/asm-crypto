import Proofs.BlsFp12Frobenius.ARMPrepareLane

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

structure LoopPosition (base : Word) (initial curr : Arm64.State) (n : Nat) : Prop where
  pointers : Pointers base initial curr n
  pc : curr.pc = (if n = 6 then base + 140#64 else base + 48#64)
  live : curr.status = .Running
  zero : n ≠ 0 → curr.readReg64 .x0 = 0#64
  pref : Prefix (input initial) (output initial) (stack initial) initial.mem curr.mem n
  saved : ∀ p, (spill initial).Contains p → curr.mem.cells p = (captured initial).mem.cells p

inductive LoopTrace (base : Word) (initial : Arm64.State) : Nat → Arm64.State → List InstructionObservation → Prop where
  | start : LoopTrace base initial 0 (captured initial) (decodedEvents capture initial)
  | step {n : Nat} {s prepared product : Arm64.State} {seen prep mul : List InstructionObservation}
      (fits : n < 6) (before : LoopTrace base initial n s seen)
      (ready : ReadyLane base initial s ⟨n, fits⟩)
      (conjugate : PrepareTrace base initial s prepared ⟨n, fits⟩ prep)
      (scratch : ScratchLane base initial s prepared ⟨n, fits⟩)
      (multiply : ProductTrace base initial prepared product ⟨n, fits⟩ mul)
      (done : CompletedLane base initial s product ⟨n, fits⟩) :
      LoopTrace base initial (n + 1) (runDecoded count product)
        (((seen ++ prep) ++ mul) ++ decodedEvents count product)

def laneSteps : Nat := 23 + BlsFpNeg.ARM64.Standard.Actual.fullCode.length + BlsFp2MulStandard.ARM64.code.length

def loopSteps (n : Nat) : Nat := 12 + n * laneSteps

attribute [local irreducible] runDecoded

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem loop_next {base : Word} (c : Invocation base) (baseAligned : base.toNat % 4 = 0)
    {s : Arm64.State} {log : List InstructionObservation} (prior : LinkedExecution base c.cpu log s)
    (i : Fin 6) (ready : LoopPosition base c.cpu s i.val) (length : log.length = loopSteps i.val)
    (trace : LoopTrace base c.cpu i.val s log) :
    ∃ out observed, LinkedExecution base c.cpu observed out ∧ LoopPosition base c.cpu out (i.val + 1) ∧
      observed.length = loopSteps (i.val + 1) ∧ LoopTrace base c.cpu (i.val + 1) out observed := by
  have valid : i.val ≠ 6 := Nat.ne_of_lt i.isLt
  have laneReady : ReadyLane base c.cpu s i := ⟨ready.pointers, by simpa only [if_neg valid] using ready.pc, ready.live, ready.pref⟩
  obtain ⟨prepared, _, prepPath, preparedLane, prepLength, prepTrace⟩ := prepare_lane c i laneReady prior
  have entered := prior.append prepPath
  have table : TablesStable base c.cpu.mem prepared.mem := by
    intro t p held
    have away : ¬(work c.cpu).Contains p := fun hit => c.stackTable t p ⟨work_inside c p hit, held⟩
    exact (preparedLane.frame p away).trans (Prefix.tables c ready.pref t p held)
  obtain ⟨product, _, productTrace, complete, productLength, mulTrace⟩ := product_stage c i preparedLane baseAligned entered table
  have beforeFold := entered.append productTrace
  let out := runDecoded count product
  obtain ⟨pointers, memory, live, pc⟩ := count_effect i complete.pointers complete.pc
  have liveOut : out.status = .Running := live.trans complete.live
  obtain ⟨controlObs, controlled, controlLength, controlEventsExact⟩ := fragment_execution (f := .count) complete.pc
    (beforeFold.loaded c.placed .wrapper) liveOut
  have next := Prefix.advance ready.pref complete.memory c.inputValid c.outputValid (.inr c.placement) c.stackInput c.stackOutput
  have pref : Prefix (input c.cpu) (output c.cpu) (stack c.cpu) c.cpu.mem out.mem (i.val + 1) :=
    memory.symm ▸ next
  have finishPc : out.pc = (if i.val + 1 = 6 then base + 140#64 else base + 48#64) := by
    by_cases endOfLoop : i.val = 5
    · have countEnd : i.val + 1 = 6 := by omega
      simpa only [if_pos endOfLoop, if_pos countEnd] using pc
    · have countMore : i.val + 1 ≠ 6 := by omega
      simpa only [if_neg endOfLoop, if_neg countMore] using pc
  have zero : out.readReg64 .x0 = 0#64 :=
    ((Crypto.AES128CTR.ARM64.decoded_register_frame (fun n => decide (n = 0)) count product
      (by decide +kernel)).regs 0 rfl).trans complete.zero
  refine ⟨out, _, beforeFold.append controlled, ⟨pointers, finishPc, liveOut, fun _ => zero, pref, ?_⟩, ?_, ?_⟩
  swap
  · simp only [List.length_append, prepLength, productLength, controlLength, length, loopSteps, Nat.add_mul, Nat.one_mul]
    change _ + _ + _ + 3 = _
    unfold laneSteps
    omega
  · intro p held
    exact (congrArg (fun m : Arm64.Memory => m.cells p) memory).trans
      ((complete.saved p held).trans (ready.saved p held))
  · rw [controlEventsExact]
    exact .step i.isLt trace laneReady prepTrace preparedLane mulTrace complete

theorem loop_start {base : Word} (c : Invocation base) :
    ∃ obs, LinkedExecution base c.cpu obs (captured c.cpu) ∧ LoopPosition base c.cpu (captured c.cpu) 0 ∧ obs.length = loopSteps 0 ∧ LoopTrace base c.cpu 0 (captured c.cpu) obs := by
  have entry := capture_effect c
  have live : (captured c.cpu).status = .Running := entry.live.trans c.live
  have pc : c.cpu.pc = base + BitVec.ofNat 64 Fragment.capture.offset := by simpa [Fragment.offset] using c.pc
  obtain ⟨obs, trace, length, captureEventsExact⟩ := fragment_execution (f := .capture) pc (c.placed .wrapper) live
  have preserved (p : Word) (away : ¬(stack c.cpu).Contains p) :
      (captured c.cpu).mem.cells p = c.cpu.mem.cells p := by
    rw [entry.memory]
    unfold Crypto.HMACSHA256.ARM64.frameMem
    apply Crypto.HMACSHA256.ARM64.writeWords_outside
    have bound := caller_outside_delta _ (spill_valid c) p (fun hit => away (spill_inside c p hit))
    rw [spill_base] at bound
    exact bound
  have len : obs.length = 12 := length
  have count : obs.length = loopSteps 0 := by simpa only [loopSteps, Nat.zero_mul, Nat.add_zero] using len
  refine ⟨obs, trace, ⟨entry.pointers, entry.pc, live, fun h => False.elim (h rfl), ⟨?_, ?_, ?_⟩, fun _ _ => rfl⟩, count, ?_⟩
  · intro i impossible
    exact (Nat.not_lt_zero i.val impossible).elim
  · intro i _
    apply Crypto.BlsFp6Neg.fp2_bytes_agree _ _ (lane_valid c.inputValid i)
    intro p hit
    exact preserved p (fun stk => c.stackInput p ⟨stk, lane_inside c.inputValid i p hit⟩)
  · exact fun p away _ => preserved p away
  · rw [captureEventsExact]
    exact .start

set_option maxRecDepth 16000 in
theorem loop_complete {base : Word} (c : Invocation base) (baseAligned : base.toNat % 4 = 0) :
    ∃ out events, LinkedExecution base c.cpu events out ∧ LoopPosition base c.cpu out 6 ∧ events.length = loopSteps 6 ∧ LoopTrace base c.cpu 6 out events := by
  have runningPrefix (n : Nat) (bounded : n ≤ 6) :
      ∃ out events, LinkedExecution base c.cpu events out ∧ LoopPosition base c.cpu out n ∧ events.length = loopSteps n ∧ LoopTrace base c.cpu n out events := by
    induction n with
    | zero =>
      obtain ⟨events, trace, live, len, transcript⟩ := loop_start c
      exact ⟨_, events, trace, live, len, transcript⟩
    | succ n ih =>
      obtain ⟨state, events, trace, ready, len, transcript⟩ := ih (by omega)
      exact loop_next c baseAligned trace ⟨n, by omega⟩ ready len transcript
  exact runningPrefix 6 (by decide)

end Crypto.BlsFp12Frobenius.ARM64
