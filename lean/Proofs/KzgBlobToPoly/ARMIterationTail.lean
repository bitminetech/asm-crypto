import Proofs.KzgBlobToPoly.ARMIteration

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def successfulTailTrace (s : State) : List InstructionObservation :=
  decodedEvents testIndex s ++ decodedEvents [success] (tested s)

def failingTailTrace (s : State) : List InstructionObservation :=
  decodedEvents [testStatus] s

def resumeTrace (s : State) : List InstructionObservation :=
  failingTailTrace s ++ decodedEvents increment (execute testStatus s)

def checkedStatus (s : State) : State := execute testStatus s

def clearedStatus (s : State) : State := execute success s

theorem clear_effect (s : State) :
    clearedStatus s = (s.writeReg64 .x0 0).setPC (s.pc + 4#64) := by
  rfl

structure ExitPoint {base : Word} (c : Invocation base) (s : State) : Prop where
  pc : s.pc = base + 80#64
  live : s.status = .Running
  stack : s.sp = c.cpu.sp - 96#64

theorem exit_on_success {base : Word} {c : Invocation base} {s : State}
    (point : Cursor c s c.n) (res : ParserResources c s) :
    ∃ events, events.length = 3 ∧
      LinkedExecution (imageAt base) s events (clearedStatus (tested s)) ∧
      ExitPoint c (clearedStatus (tested s)) ∧
      (clearedStatus (tested s)).readReg64 .x0 = 0 ∧
      (clearedStatus (tested s)).mem = s.mem ∧ events = successfulTailTrace s := by
  have loc : (tested s).pc = base + 76#64 := by rw [test_address point (Nat.le_refl _), if_pos (Nat.le_refl _)]
  have eq := clear_effect (tested s)
  have live : (clearedStatus (tested s)).status = .Running := by
    rw [eq, test_effect]
    exact point.live
  obtain ⟨first, nFirst, left, firstEq⟩ := test_path point res
  have liveAfter : (runDecoded [success] (tested s)).status = .Running := live
  obtain ⟨last, replay, right⟩ := wrapper_fragment fragments_checked.2.2.2.2.2.2.1 loc
    (left.keeps_code (res.loaded .wrapper)) liveAfter
  refine ⟨first ++ last, ?_, left.append right, ⟨?_, live, ?_⟩, ?_, ?_, ?_⟩
  · rw [List.length_append, nFirst, replay.event_count]
    rfl
  · rw [eq]
    change (tested s).pc + 4#64 = _
    rw [loc, BitVec.add_assoc]
    rfl
  · rw [eq, test_effect]
    exact point.stack
  · rw [eq]
    rfl
  · rw [eq, test_effect]
    rfl
  · rw [successfulTailTrace, firstEq, replay.decoded_events]

theorem exit_on_reject {base : Word} {c : Invocation base} {before s : State} {i : Nat}
    {events : List InstructionObservation} (point : Cursor c before i)
    (iteration : Iteration c before s i events) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (failure : s.readReg64 .x0 = 10) :
    ∃ events, events.length = 1 ∧ LinkedExecution (imageAt base) s events (checkedStatus s) ∧
      ExitPoint c (checkedStatus s) ∧ (checkedStatus s).readReg64 .x0 = 10 ∧
      (checkedStatus s).mem = s.mem ∧ events = failingTailTrace s := by
  have eq := status_effect s
  rw [failure, if_neg (by decide : (10 : Word) ≠ 0)] at eq
  have live : (checkedStatus s).status = .Running := by rw [checkedStatus, eq]; exact iteration.live
  have liveAfter : (runDecoded [testStatus] s).status = .Running := live
  obtain ⟨last, replay, right⟩ := wrapper_fragment fragments_checked.2.2.2.2.1 iteration.returned loaded liveAfter
  refine ⟨last, replay.event_count.trans rfl, right, ⟨?_, live, ?_⟩, ?_, ?_, replay.decoded_events⟩
  · rw [checkedStatus, eq]
    change s.pc + 16#64 = _
    rw [iteration.returned, BitVec.add_assoc]
    rfl
  · rw [checkedStatus, eq]
    exact iteration.stack.trans point.stack
  · rw [checkedStatus, eq]
    exact failure
  · rw [checkedStatus, eq]
    rfl

def nextState (s : State) : State := advanced (checkedStatus s)

theorem resume {base : Word} {c : Invocation base} {before s : State} {i : Nat}
    {events : List InstructionObservation} (point : Cursor c before i)
    (iteration : Iteration c before s i events) (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (ok : s.readReg64 .x0 = 0) :
    ∃ events, events.length = 3 ∧ LinkedExecution (imageAt base) s events (nextState s) ∧
      Cursor c (nextState s) (i + 1) ∧ (nextState s).mem = s.mem ∧
      events = resumeTrace s := by
  have eq := status_effect s
  rw [ok, if_pos rfl] at eq
  have live : (checkedStatus s).status = .Running := by rw [checkedStatus, eq]; exact iteration.live
  have liveAfter : (runDecoded [testStatus] s).status = .Running := live
  obtain ⟨first, replay, left⟩ := wrapper_fragment fragments_checked.2.2.2.2.1 iteration.returned loaded liveAfter
  have nextPC : (checkedStatus s).pc = base + 68#64 := by
    rw [checkedStatus, eq]
    change s.pc + 4#64 = _
    rw [iteration.returned, BitVec.add_assoc]
    rfl
  have nextLive : (nextState s).status = .Running := by rw [nextState, advance_effect]; exact live
  obtain ⟨last, latch, right⟩ := wrapper_fragment fragments_checked.2.2.2.2.2.1 nextPC
    (left.keeps_code loaded) nextLive
  refine ⟨first ++ last, ?_, left.append right, ⟨?_, nextLive, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [List.length_append, replay.event_count, latch.event_count]
    rfl
  · rw [nextState, advance_effect]
    change (checkedStatus s).pc - 24#64 = _
    rw [nextPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · rw [nextState, advance_effect, checkedStatus, eq]
    exact iteration.stack.trans point.stack
  · rw [nextState, advance_effect, checkedStatus, eq]
    exact iteration.output.trans point.output
  · rw [nextState, advance_effect, checkedStatus, eq]
    exact iteration.input.trans point.input
  · rw [nextState, advance_effect, checkedStatus, eq]
    exact iteration.count.trans point.count
  · rw [nextState, advance_effect, checkedStatus, eq]
    change s.readReg64 .x22 + 1#64 = _
    rw [iteration.index, point.index, BitVec.ofNat_add]
  · rw [nextState, advance_effect, checkedStatus, eq]
    rfl
  · rw [resumeTrace, failingTailTrace, replay.decoded_events, latch.decoded_events]
    rfl

end Crypto.Kzg.BlobToPoly.ARM64
