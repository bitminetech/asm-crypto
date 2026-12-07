import Proofs.P256PointLoad.ARMEntryTiming
import Proofs.P256PointLoad.ARMRangeTiming
import Proofs.P256PointLoad.ARMReturn
import Proofs.P256PointLoad.ARMParsed

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.P256.ModPow.ARM64 (PublicFlow operations checkedFlow fixedRegisters paired_flow)

set_option maxRecDepth 14000
set_option maxHeartbeats 7500000

private def storeFlow (offset : BitVec 12) : PublicFlow :=
  (⟨(storeCoordinate offset)[0]!, [15]⟩ : Arm64.Instr × List (BitVec 5)) ::
    fixedRegisters [15] ((storeCoordinate offset).drop 1)

theorem store_events_public {s t : State} (axis : Coordinate) (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (liveS : (storedCoordinate axis s).status = .Running) (liveT : (storedCoordinate axis t).status = .Running) :
    decodedEvents (storeCoordinate (BitVec.ofNat 12 (stackOffset axis))) s =
      decodedEvents (storeCoordinate (BitVec.ofNat 12 (stackOffset axis))) t := by
  let flow := storeFlow (BitVec.ofNat 12 (stackOffset axis))
  have plan : operations flow = storeCoordinate (BitVec.ofNat 12 (stackOffset axis)) := by cases axis <;> rfl
  have checked : checkedFlow [] flow = true := by cases axis <;> decide +kernel
  have noFlags : Crypto.AES128CTR.ARM64.needsFlags (operations flow) = false := by cases axis <;> decide +kernel
  have publicRegs : PublicRegisters [] s t := ⟨pc, stack, fun _ h => by cases h⟩
  exact plan ▸ (paired_flow flow publicRegs (fun h => by rw [noFlags] at h; contradiction) checked
    (plan.symm ▸ liveS) (plan.symm ▸ liveT)).1

theorem start_pc_public {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b) :
    (tagDispatch a.cpu).pc = (tagDispatch b.cpu).pc := by
  rw [(started a).pc, (started b).pc]
  by_cases tag : validTag a.cpu
  · rw [if_pos tag, if_pos (same.tag.mp tag)]
  · rw [if_neg tag, if_neg (fun h => tag (same.tag.mpr h))]

theorem checked_pc_public {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b)
    {s t : State} {axis : Coordinate} (left : CoordinateStep a axis s) (right : CoordinateStep b axis t) :
    s.pc = t.pc := by rw [left.pc, right.pc, same.coordinate axis]

theorem paired_return {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b)
    {s t : State} (left : Engine a s) (right : Engine b t) (siteA : s.pc = base + 468#64)
    (siteB : t.pc = base + 468#64) :
    ∃ events, LinkedExecution (imageAt base) s events (runDecoded leave s) ∧
      LinkedExecution (imageAt base) t events (runDecoded leave t) := by
  obtain ⟨el, runA, _, _, _, obsA⟩ := restore_caller left siteA
  obtain ⟨er, runB, _, _, _, obsB⟩ := restore_caller right siteB
  have sameStack := (same.current_addresses left right (siteA.trans siteB.symm)).stack
  have traces : el = er := by rw [obsA, obsB, siteA, siteB, sameStack, same.returnAddress]
  exact ⟨el, runA, traces.symm ▸ runB⟩

theorem accepted_events_public {base : BitVec 64} {a b : Invocation base} (same : SamePublic a b)
    (tag : validTag a.cpu) (xBound : coordinateValue .x a.cpu < prime)
    (yBound : coordinateValue .y a.cpu < prime) :
    parsingEvents a.cpu = parsingEvents b.cpu := by
  obtain ⟨_, _, startA, _, _⟩ := engine_start a
  obtain ⟨_, _, startB, _, _⟩ := engine_start b
  have pcA : (tagDispatch a.cpu).pc = base + BitVec.ofNat 64 (checkOffset .x) := by
    rw [(started a).pc, if_pos tag]
    rfl
  have pcB : (tagDispatch b.cpu).pc = base + BitVec.ofNat 64 (checkOffset .x) :=
    (start_pc_public same).symm.trans pcA
  have xObs := coordinate_events_public same startA startB .x (pcA.trans pcB.symm)
  obtain ⟨_, _, xA, _, _⟩ := coordinate_step startA .x pcA
  obtain ⟨_, _, xB, _, _⟩ := coordinate_step startB .x pcB
  have xSiteA : (nativeCoordinate .x (tagDispatch a.cpu)).pc = base + BitVec.ofNat 64 (storeOffset .x) := by
    rw [xA.pc, if_pos xBound]
  have xSiteB := (checked_pc_public same xA xB).symm.trans xSiteA
  obtain ⟨_, _, xSavedA, _, _⟩ := stored_step xA.engine .x xSiteA
  obtain ⟨_, _, xSavedB, _, _⟩ := stored_step xB.engine .x xSiteB
  have putX := store_events_public .x (xSiteA.trans xSiteB.symm)
    (same.current_addresses xA.engine xB.engine (xSiteA.trans xSiteB.symm)).stack
    xSavedA.engine.active xSavedB.engine.active
  have ySiteA : (storedCoordinate .x (nativeCoordinate .x (tagDispatch a.cpu))).pc =
      base + BitVec.ofNat 64 (checkOffset .y) := xSavedA.pc
  have ySiteB : (storedCoordinate .x (nativeCoordinate .x (tagDispatch b.cpu))).pc =
      base + BitVec.ofNat 64 (checkOffset .y) := xSavedB.pc
  have yObs := coordinate_events_public same xSavedA.engine xSavedB.engine .y (ySiteA.trans ySiteB.symm)
  obtain ⟨_, _, yA, _, _⟩ := coordinate_step xSavedA.engine .y ySiteA
  obtain ⟨_, _, yB, _, _⟩ := coordinate_step xSavedB.engine .y ySiteB
  have yStoreA : (nativeCoordinate .y (storedCoordinate .x (nativeCoordinate .x (tagDispatch a.cpu)))).pc =
      base + BitVec.ofNat 64 (storeOffset .y) := by rw [yA.pc, if_pos yBound]
  have yStoreB := (checked_pc_public same yA yB).symm.trans yStoreA
  obtain ⟨_, _, ySavedA, _, _⟩ := stored_step yA.engine .y yStoreA
  obtain ⟨_, _, ySavedB, _, _⟩ := stored_step yB.engine .y yStoreB
  have putY := store_events_public .y (yStoreA.trans yStoreB.symm)
    (same.current_addresses yA.engine yB.engine (yStoreA.trans yStoreB.symm)).stack
    ySavedA.engine.active ySavedB.engine.active
  exact congrArg₂ List.append
    (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append (entry_events_public same) xObs) putX) yObs) putY

end Crypto.P256.PointLoad.ARM64
