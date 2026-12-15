import Proofs.P256PointLoad.ARMCurveTiming
import Proofs.P256PointLoad.ARMScheduled

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)

set_option maxRecDepth 14500
set_option maxHeartbeats 9000000

private theorem paired_start {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b) :
    ∃ events, LinkedExecution (imageAt base) a.cpu events (tagDispatch a.cpu) ∧
      LinkedExecution (imageAt base) b.cpu events (tagDispatch b.cpu) ∧
      Engine a (tagDispatch a.cpu) ∧ Engine b (tagDispatch b.cpu) := by
  obtain ⟨el, runA, readyA, _, obsA⟩ := engine_start a
  obtain ⟨er, runB, readyB, _, obsB⟩ := engine_start b
  have traces := obsA.trans ((entry_events_public same).trans obsB.symm)
  exact ⟨el, runA, traces.symm ▸ runB, readyA, readyB⟩

private theorem paired_coordinate {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b)
    {s t : State} (left : Engine a s) (right : Engine b t) (axis : Coordinate)
    (siteA : s.pc = base + BitVec.ofNat 64 (checkOffset axis))
    (siteB : t.pc = base + BitVec.ofNat 64 (checkOffset axis)) :
    ∃ events, LinkedExecution (imageAt base) s events (nativeCoordinate axis s) ∧
      LinkedExecution (imageAt base) t events (nativeCoordinate axis t) ∧
      CoordinateStep a axis (nativeCoordinate axis s) ∧ CoordinateStep b axis (nativeCoordinate axis t) := by
  obtain ⟨el, runA, readyA, _, obsA⟩ := coordinate_step left axis siteA
  obtain ⟨er, runB, readyB, _, obsB⟩ := coordinate_step right axis siteB
  have traces := obsA.trans ((coordinate_events_public same left right axis (siteA.trans siteB.symm)).trans obsB.symm)
  exact ⟨el, runA, traces.symm ▸ runB, readyA, readyB⟩

private theorem paired_store {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b)
    {s t : State} (left : Engine a s) (right : Engine b t) (axis : Coordinate)
    (siteA : s.pc = base + BitVec.ofNat 64 (storeOffset axis))
    (siteB : t.pc = base + BitVec.ofNat 64 (storeOffset axis)) :
    ∃ events, LinkedExecution (imageAt base) s events (storedCoordinate axis s) ∧
      LinkedExecution (imageAt base) t events (storedCoordinate axis t) ∧
      StoredStep a axis s (storedCoordinate axis s) ∧ StoredStep b axis t (storedCoordinate axis t) := by
  obtain ⟨el, runA, readyA, _, obsA⟩ := stored_step left axis siteA
  obtain ⟨er, runB, readyB, _, obsB⟩ := stored_step right axis siteB
  have pc := siteA.trans siteB.symm
  have stack := (same.current_addresses left right pc).stack
  have observed := store_events_public axis pc stack readyA.engine.active readyB.engine.active
  have traces := obsA.trans (observed.trans obsB.symm)
  exact ⟨el, runA, traces.symm ▸ runB, readyA, readyB⟩

private theorem leave_pc {base : BitVec 64} {c : Invocation base} {s : State} (ready : Engine c s)
    (site : s.pc = base + 468#64) : (runDecoded leave s).pc = c.cpu.readReg64 .lr := by
  obtain ⟨_, _, _, restored, _, _⟩ := restore_caller ready site
  exact restored.pc

private theorem paired_valid {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b)
    (tag : validTag a.cpu) (xBound : coordinateValue .x a.cpu < prime)
    (yBound : coordinateValue .y a.cpu < prime) :
    ∃ events outA outB, LinkedExecution (imageAt base) a.cpu events outA ∧
      LinkedExecution (imageAt base) b.cpu events outB ∧
      outA.pc = a.cpu.readReg64 .lr ∧ outB.pc = b.cpu.readReg64 .lr := by
  have xBoundB : coordinateValue .x b.cpu < prime := same.coordinate .x ▸ xBound
  have yBoundB : coordinateValue .y b.cpu < prime := same.coordinate .y ▸ yBound
  obtain ⟨ea, parseA, parsedA, _, obsA⟩ := parse_accepted a tag xBound yBound
  obtain ⟨eb, parseB, parsedB, _, obsB⟩ := parse_accepted b (same.tag.mp tag) xBoundB yBoundB
  have parses := obsA.trans ((accepted_events_public same tag xBound yBound).trans obsB.symm)
  obtain ⟨fieldEvents, s, t, mathA, mathB, calculatedA, calculatedB⟩ :=
    compute_paired same parsedA parsedB xBound yBound
  obtain ⟨curveEvents, u, v, curveA, curveB, resultA, resultB⟩ := paired_curve_result same calculatedA calculatedB
  obtain ⟨back, endA, endB⟩ := paired_return same resultA.engine resultB.engine resultA.pc resultB.pc
  refine ⟨ea ++ fieldEvents ++ curveEvents ++ back, runDecoded leave u, runDecoded leave v,
    (((parseA.append mathA).append curveA).append endA), ?_, leave_pc resultA.engine resultA.pc, leave_pc resultB.engine resultB.pc⟩
  rw [parses]
  exact (((parseB.append mathB).append curveB).append endB)

theorem paired_returning {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b) :
    ∃ events outA outB, LinkedExecution (imageAt base) a.cpu events outA ∧
      LinkedExecution (imageAt base) b.cpu events outB ∧
      outA.pc = a.cpu.readReg64 .lr ∧ outB.pc = b.cpu.readReg64 .lr := by
  by_cases tag : validTag a.cpu
  · by_cases xBound : coordinateValue .x a.cpu < prime
    · by_cases yBound : coordinateValue .y a.cpu < prime
      · exact paired_valid same tag xBound yBound
      · obtain ⟨entryTrace, startA, startB, readyA, readyB⟩ := paired_start same
        have sites : (tagDispatch a.cpu).pc = base + BitVec.ofNat 64 (checkOffset .x) := by
          rw [(started a).pc, if_pos tag]
          rfl
        obtain ⟨xEvents, xTraceA, xTraceB, checkA, checkB⟩ := paired_coordinate same readyA readyB .x
          sites ((start_pc_public same).symm.trans sites)
        have stored : _ = base + BitVec.ofNat 64 (storeOffset .x) := checkA.pc.trans (by rw [if_pos xBound])
        obtain ⟨stores, storeA, storeB, savedA, savedB⟩ := paired_store same checkA.engine checkB.engine .x
          stored ((checked_pc_public same checkA checkB).symm.trans stored)
        obtain ⟨yEvents, yTraceA, yTraceB, yA, yB⟩ :=
          paired_coordinate same savedA.engine savedB.engine .y savedA.pc savedB.pc
        have returnA : _ = base + 468#64 := yA.pc.trans (by rw [if_neg yBound])
        obtain ⟨tail, endA, endB⟩ := paired_return same yA.engine yB.engine returnA
          ((checked_pc_public same yA yB).symm.trans returnA)
        exact ⟨entryTrace ++ xEvents ++ stores ++ yEvents ++ tail, _, _,
          ((((startA.append xTraceA).append storeA).append yTraceA).append endA),
          ((((startB.append xTraceB).append storeB).append yTraceB).append endB),
        leave_pc yA.engine returnA, leave_pc yB.engine ((checked_pc_public same yA yB).symm.trans returnA)⟩
    · obtain ⟨entryTrace, startA, startB, readyA, readyB⟩ := paired_start same
      have sites : (tagDispatch a.cpu).pc = base + BitVec.ofNat 64 (checkOffset .x) := by
        rw [(started a).pc, if_pos tag]
        rfl
      obtain ⟨xEvents, xa, xb, xA, xB⟩ := paired_coordinate same readyA readyB .x
        sites ((start_pc_public same).symm.trans sites)
      have returnA : _ = base + 468#64 := xA.pc.trans (by rw [if_neg xBound])
      obtain ⟨tail, endA, endB⟩ := paired_return same xA.engine xB.engine returnA
        ((checked_pc_public same xA xB).symm.trans returnA)
      exact ⟨entryTrace ++ xEvents ++ tail, _, _, (startA.append xa).append endA, (startB.append xb).append endB,
        leave_pc xA.engine returnA, leave_pc xB.engine ((checked_pc_public same xA xB).symm.trans returnA)⟩
  · obtain ⟨entryTrace, startA, startB, readyA, readyB⟩ := paired_start same
    have returnA : (tagDispatch a.cpu).pc = base + 468#64 := by rw [(started a).pc, if_neg tag]
    obtain ⟨tail, endA, endB⟩ := paired_return same readyA readyB returnA ((start_pc_public same).symm.trans returnA)
    exact ⟨entryTrace ++ tail, _, _, startA.append endA, startB.append endB,
        leave_pc readyA returnA, leave_pc readyB ((start_pc_public same).symm.trans returnA)⟩

theorem paired_execution {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b) :
    ∃ events outA outB, LinkedExecution (imageAt base) a.cpu events outA ∧
      LinkedExecution (imageAt base) b.cpu events outB := by
  obtain ⟨events,left,right,runA,runB,_,_⟩ := paired_returning same
  exact ⟨events,left,right,runA,runB⟩

theorem paired_scheduled {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b)
    (envA : a.Environment) (envB : b.Environment) :
    ∃ events outA outB, LinkedSchedule (imageAt base) envA 0 a.cpu events outA ∧
      LinkedSchedule (imageAt base) envB 0 b.cpu events outB := by
  obtain ⟨events, _, _, normalA, normalB⟩ := paired_execution same
  obtain ⟨outA, runA, _, _⟩ := normalA.scheduled envA a.permissions 0 a.cpu rfl (fun _ _ => rfl)
  obtain ⟨outB, runB, _, _⟩ := normalB.scheduled envB b.permissions 0 b.cpu rfl (fun _ _ => rfl)
  exact ⟨events, outA, outB, runA, runB⟩

end Crypto.P256.PointLoad.ARM64
