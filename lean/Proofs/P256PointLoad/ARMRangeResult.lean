import Proofs.P256PointLoad.ARMParsed
import Proofs.P256PointLoad.ARMReturn

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.FrFromBytes.ARM64 (statusState status_effect)

set_option maxRecDepth 14000
set_option maxHeartbeats 7000000

private theorem local_x_status (s : State) : (runDecoded [xReject] s).readReg64 .x0 = s.readReg64 .x0 := by
  rw [xReject, reject_if_carry]
  rfl

private theorem check_x_status (s : State) (reads : coordinateGrants s 1) (modulus : modulusGrants s) :
    (nativeCoordinate .x s).readReg64 .x0 = s.readReg64 .x0 := by
  have code := (check_core_effect s 1 reads modulus).code
  change (runDecoded checkX s).readReg64 .x0 = _
  rw [checkX, run_append]
  exact (local_x_status _).trans code

private theorem local_y_status (s : State) :
    (runDecoded [yReject] (runDecoded [.moveWide .W64 .MOVZ .x0 5 0] s)).readReg64 .x0 = 5#64 := by
  rw [yReject, reject_if_carry, status_effect]
  simp [statusState, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write]

private theorem check_y_status (s : State) : (nativeCoordinate .y s).readReg64 .x0 = 5#64 := by
  change (runDecoded checkY s).readReg64 .x0 = _
  rw [checkY, run_append]
  exact local_y_status _

private theorem begin_validation {base : BitVec 64} (c : Invocation base) (tag : validTag c.cpu) :
    ∃ events t, LinkedExecution (imageAt base) c.cpu events t ∧ Engine c t ∧
      t.pc = base + BitVec.ofNat 64 (checkOffset .x) ∧ t.readReg64 .x0 = 5#64 ∧ events.length = tagPrefix.length := by
  obtain ⟨events, trace, ready, count, _⟩ := engine_start c
  have state := started c
  have pc := state.pc
  rw [if_pos tag] at pc
  exact ⟨events, _, trace, ready, pc, state.code, count⟩

private theorem parse_first {base : BitVec 64} {c : Invocation base} {s : State} (engine : Engine c s)
    (site : s.pc = base + BitVec.ofNat 64 (checkOffset .x)) :
    ∃ events t, LinkedExecution (imageAt base) s events t ∧ CoordinateStep c .x t ∧
      t.readReg64 .x0 = s.readReg64 .x0 ∧ events.length = checkX.length := by
  obtain ⟨event, trace, effect, count, _⟩ := coordinate_step engine .x site
  have status := check_x_status s (engine_coordinate_grants engine 1 (by decide)) (engine_modulus_grants engine)
  exact ⟨event, _, trace, effect, status, count⟩

private theorem parse_second {base : BitVec 64} {c : Invocation base} {s : State} (state : CoordinateStep c .x s)
    (inRange : coordinateValue .x c.cpu < prime) :
    ∃ events t, LinkedExecution (imageAt base) s events t ∧ CoordinateStep c .y t ∧ t.readReg64 .x0 = 5#64 ∧
        events.length = 3 + checkY.length := by
  have pc := state.pc
  rw [if_pos inRange] at pc
  obtain ⟨storeEvents, store, saved, storedCount, _⟩ := stored_step state.engine .x pc
  have atY : (storedCoordinate .x s).pc = base + BitVec.ofNat 64 (checkOffset .y) := saved.pc
  obtain ⟨yEvents, test, y, yCount, _⟩ := coordinate_step saved.engine .y atY
  exact ⟨storeEvents ++ yEvents, _, store.append test, y, check_y_status _, by rw [List.length_append, storedCount, yCount]; rfl⟩

private theorem return_invalid {base : BitVec 64} {c : Invocation base} {s : State} (axis : Coordinate)
    (step : CoordinateStep c axis s) (outside : ¬ coordinateValue axis c.cpu < prime) (invalid : s.readReg64 .x0 = 5#64) :
    ∃ events out, LinkedExecution (imageAt base) s events out ∧ Restored c.cpu out ∧
      out.status = .Running ∧ out.readReg64 .x0 = 5#64 ∧ KeepsShared c out ∧ events.length = leave.length := by
  have position := step.pc
  rw [if_neg outside] at position
  obtain ⟨done, back, returned, restored, count, _⟩ := restore_caller step.engine position
  refine ⟨done, _, back, restored, returned.running, returned.code.trans invalid, ?_, count⟩
  intro region member p within
  rw [returned.memory]
  exact step.engine.shared region member p within

theorem reject_coordinate {base : BitVec 64} (c : Invocation base) (tag : validTag c.cpu)
    (outside : ¬ coordinateValue .x c.cpu < prime ∨ ¬ coordinateValue .y c.cpu < prime) :
    ∃ events out, LinkedExecution (imageAt base) c.cpu events out ∧ Restored c.cpu out ∧
      out.status = .Running ∧ out.readReg64 .x0 = 5#64 ∧ KeepsShared c out ∧ events.length ≤ 60 := by
  obtain ⟨initial, _, openTrace, engine, startPC, startStatus, startCount⟩ := begin_validation c tag
  obtain ⟨xEvents, _, xTrace, parsedX, statusX, xCount⟩ := parse_first engine startPC
  by_cases xIn : coordinateValue .x c.cpu < prime
  · have yOut : ¬ coordinateValue .y c.cpu < prime := outside.resolve_left (fun reject => reject xIn)
    obtain ⟨yEvents, _, yTrace, parsedY, statusY, yCount⟩ := parse_second parsedX xIn
    obtain ⟨endEvents, out, endTrace, restored, live, error, shared, endCount⟩ := return_invalid .y parsedY yOut statusY
    exact ⟨initial ++ xEvents ++ yEvents ++ endEvents, out,
      (((openTrace.append xTrace).append yTrace).append endTrace), restored, live, error, shared, by
        simp only [List.length_append, startCount, xCount, yCount, endCount]; decide +revert⟩
  · obtain ⟨endEvents, out, endTrace, restored, live, error, shared, endCount⟩ := return_invalid .x parsedX xIn (statusX.trans startStatus)
    exact ⟨initial ++ xEvents ++ endEvents, out, ((openTrace.append xTrace).append endTrace), restored, live, error, shared, by
        simp only [List.length_append, startCount, xCount, endCount]; decide +revert⟩

end Crypto.P256.PointLoad.ARM64
