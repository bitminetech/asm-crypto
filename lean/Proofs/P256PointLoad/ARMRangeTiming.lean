import Proofs.P256PointLoad.ARMPublicInput
import Proofs.KzgFrFromBytes.ARMTracePrefix

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Kzg.FrFromBytes.ARM64 (statusState status_effect compareEvents)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModPow.ARM64 (PublicFlow operations fixedRegisters paired_flow)

set_option maxRecDepth 15000
set_option maxHeartbeats 700000

private def coreInputs : List (BitVec 5) := [20, 28]
private def readFlow (offset : BitVec 12) : PublicFlow :=
  ([(coordinateAddress offset, [15, 28])] : PublicFlow) ++ fixedRegisters [15, 28] loadCoordinate ++
    ([(readModulus[0]!, [28]), (readModulus[1]!, [])] : PublicFlow)

private theorem core_registers {s t : State} (same : PublicAddresses s t) : PublicRegisters coreInputs s t := by
  refine ⟨same.pc, same.stack, ?_⟩
  intro r member
  simp only [coreInputs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with eq | eq <;> subst r
  exacts [same.input, same.constants]

private theorem read_program (offset : BitVec 12) :
    operations (readFlow offset) ++ compareModulus = checkCore offset := by rfl

open Arm64 in
private theorem comparison_events (s : State) :
    decodedEvents compareModulus s = compareEvents s.pc s.sp := by
  simp (config := {decide := true}) [compareModulus, compareEvents, decodedEvents, instructionObservation,
    dataAccesses, execInstWithSvc, execAddSubShift, execAddSubCarry, evalAddSub, shiftVal, shift64,
    State.readReg, State.writeReg, State.writeReg64, Reg.xzr, State.setPState, State.advancePC, BitVec.add_assoc]

theorem coordinate_reads_public {s t : State} (same : PublicAddresses s t) (axis : Coordinate)
    (liveS : (runDecoded (checkCore (BitVec.ofNat 12 (keyOffset axis))) s).status = .Running)
    (liveT : (runDecoded (checkCore (BitVec.ofNat 12 (keyOffset axis))) t).status = .Running) :
    decodedEvents (checkCore (BitVec.ofNat 12 (keyOffset axis))) s =
      decodedEvents (checkCore (BitVec.ofNat 12 (keyOffset axis))) t := by
  let offset := BitVec.ofNat 12 (keyOffset axis)
  let plan := readFlow offset
  have checked : Crypto.P256.ModPow.ARM64.checkedFlow coreInputs plan = true := by
    cases axis <;> decide +kernel
  have noFlags : Crypto.AES128CTR.ARM64.needsFlags (operations plan) = false := by
    cases axis <;> decide +kernel
  rw [← read_program offset, run_append, (compare_effect _).status] at liveS liveT
  obtain ⟨front, rest⟩ := paired_flow plan (core_registers same)
    (fun impossible => by rw [noFlags] at impossible; contradiction) checked liveS liveT
  rw [← read_program offset, decodedEvents_append, decodedEvents_append, front,
    comparison_events, comparison_events, rest.pc, rest.stack]

theorem conditional_event_eq {s t : State} (condition : Arm64.CondCode) (delta : BitVec 64)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (decision : Arm64.ConditionHolds condition s.pstate = Arm64.ConditionHolds condition t.pstate) :
    instructionObservation (.bCond condition delta) s = instructionObservation (.bCond condition delta) t := by
  by_cases taken : Arm64.ConditionHolds condition t.pstate = true <;>
    simp [instructionObservation, dataAccesses, Arm64.execInstWithSvc, Arm64.State.setPC,
      Arm64.State.advancePC, pc, stack, decision, taken]

private theorem public_carry {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b)
    {s t : State} (left : Engine a s) (right : Engine b t) (axis : Coordinate)
    (first : CoordinateCheck (BitVec.ofNat 12 (keyOffset axis)) s
      (runDecoded (checkCore (BitVec.ofNat 12 (keyOffset axis))) s))
    (second : CoordinateCheck (BitVec.ofNat 12 (keyOffset axis)) t
      (runDecoded (checkCore (BitVec.ofNat 12 (keyOffset axis))) t)) :
    (runDecoded (checkCore (BitVec.ofNat 12 (keyOffset axis))) s).pstate.c =
      (runDecoded (checkCore (BitVec.ofNat 12 (keyOffset axis))) t).pstate.c := by
  rw [branch_condition first, branch_condition second]
  have agree := (canonical_value left axis).trans
    ((by rw [same.coordinate axis] : (coordinateValue axis a.cpu < prime) ↔ (coordinateValue axis b.cpu < prime)).trans
      (canonical_value right axis).symm)
  by_cases small : isCanonical s (BitVec.ofNat 12 (keyOffset axis))
  · rw [if_pos small, if_pos (agree.mp small)]
  · rw [if_neg small, if_neg (fun h => small (agree.mpr h))]

private theorem y_events {u v : State} (pc : u.pc = v.pc) (sp : u.sp = v.sp)
    (carry : u.pstate.c = v.pstate.c) :
    decodedEvents [.moveWide .W64 .MOVZ .x0 5 0, yReject] u =
      decodedEvents [.moveWide .W64 .MOVZ .x0 5 0, yReject] v := by
  have advance (start : State) :
      Arm64.execInstWithSvc Arm64.noSyscalls (.moveWide .W64 .MOVZ .x0 5 0) start = statusState start 5 :=
    status_effect start 5
  have status (start : State) : instructionObservation (.moveWide .W64 .MOVZ .x0 5 0) start =
      ⟨start.pc, start.pc + 4#64, start.sp, start.sp, []⟩ := by
    unfold instructionObservation
    rw [advance]
    rfl
  have final : instructionObservation yReject (statusState u 5) = instructionObservation yReject (statusState v 5) :=
    conditional_event_eq .CS 0x11c#64 (congrArg (· + 4#64) pc) sp carry
  simp only [decodedEvents, advance, status, pc, sp, final]

theorem coordinate_events_public {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b)
    {s t : State} (left : Engine a s) (right : Engine b t) (axis : Coordinate) (site : s.pc = t.pc) :
    decodedEvents (coordinatesCode axis) s = decodedEvents (coordinatesCode axis) t := by
  let offset := BitVec.ofNat 12 (keyOffset axis)
  have fit : offset.toNat + 32 ≤ 65 := by cases axis <;> decide
  have first := check_core_effect s offset (engine_coordinate_grants left offset fit) (engine_modulus_grants left)
  have second := check_core_effect t offset (engine_coordinate_grants right offset fit) (engine_modulus_grants right)
  have publicAddr := same.current_addresses left right site
  have reads := coordinate_reads_public publicAddr axis (first.running.trans left.active) (second.running.trans right.active)
  have carry := public_carry same left right axis first second
  have pc := first.pc.trans (congrArg (· + 52#64) site |>.trans second.pc.symm)
  have sp := first.stack.trans (publicAddr.stack.trans second.stack.symm)
  cases axis
  · have final := conditional_event_eq .CS 0x164#64 pc sp carry
    change instructionObservation xReject (runDecoded (checkCore 1) s) =
      instructionObservation xReject (runDecoded (checkCore 1) t) at final
    have tail : decodedEvents [xReject] (runDecoded (checkCore 1) s) =
        decodedEvents [xReject] (runDecoded (checkCore 1) t) := congrArg (fun event => [event]) final
    change decodedEvents checkX s = decodedEvents checkX t
    rw [checkX, decodedEvents_append, decodedEvents_append]
    exact congrArg₂ List.append reads tail
  · have tail := y_events pc sp carry
    change decodedEvents checkY s = decodedEvents checkY t
    rw [checkY, decodedEvents_append, decodedEvents_append]
    exact congrArg₂ List.append reads tail

end Crypto.P256.PointLoad.ARM64
