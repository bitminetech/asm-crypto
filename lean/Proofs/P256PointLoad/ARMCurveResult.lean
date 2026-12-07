import Proofs.P256PointLoad.ARMFieldSchedule
import Proofs.P256PointLoad.ARMFinish

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs)

set_option maxRecDepth 14000
set_option maxHeartbeats 9000000

private theorem scan_checked : checkStraightLine codeImage 404 compareOutput = true := by decide +kernel
private theorem compare_checked : checkStraightLine codeImage 460 [compareResult] = true := by decide +kernel

private theorem success_effect (s : State) : runDecoded [successStatus] s = (s.writeReg64 .x0 0#64).advancePC := by
  simp [successStatus, runDecoded, Arm64.execInstWithSvc, Arm64.State.writeReg, Arm64.State.writeReg64]

structure CurveResult {base : BitVec 64} (c : Invocation base) (s t : State) : Prop where
  engine : Engine c t
  pc : t.pc = base + 468#64
  status : t.readReg64 .x0 = if onCurve (coordinateValue .x c.cpu) (coordinateValue .y c.cpu) then 0#64 else 5#64
  memory : t.mem = s.mem

theorem scan_coordinates {base : BitVec 64} {c : Invocation base} {s : State} (calculated : Computed c s) :
    let t := runDecoded compareOutput s
    ∃ events, LinkedExecution (imageAt base) s events t ∧ Engine c t ∧ t.pc = base + 460#64 ∧
      t.readReg64 .x0 = 5#64 ∧ t.mem = s.mem ∧
      (t.readReg64 .x9 = 0#64 ↔ onCurve (coordinateValue .x c.cpu) (coordinateValue .y c.cpu) = true) ∧ events.length = 14 ∧ events = decodedEvents compareOutput s := by
  let scanned := runDecoded compareOutput s
  have span (i : Nat) (h : i + 8 ≤ 128) : s.mem.canRead (s.sp + BitVec.ofNat 64 i) 8 = true :=
    caller_region_read s.mem (localsRegion s) calculated.engine.work.localsRead.valid calculated.engine.work.localsRead.read i 8 h
  have square : ReadBlock s.mem (s.sp + 96#64) :=
    ⟨span 96 (by decide), by simpa only [BitVec.add_assoc] using span 104 (by decide),
      by simpa only [BitVec.add_assoc] using span 112 (by decide),
      by simpa only [BitVec.add_assoc] using span 120 (by decide)⟩
  have curve : ReadBlock s.mem s.sp :=
    ⟨by simpa using span 0 (by decide), span 8 (by decide), span 16 (by decide), span 24 (by decide)⟩
  have effect := compare_output_effect s square curve
  have live := effect.running.trans calculated.engine.active
  have sameRegs : EngineRegisters s scanned := ⟨effect.input, effect.output, effect.pool, effect.stack, live⟩
  have scanEngine := engine_after_read calculated.engine sameRegs effect.memory
  obtain ⟨seen, scan⟩ := fragment_replay scan_checked calculated.pc (calculated.engine.code .parent) live
  have scannedTrace := replay_linked (imageAt := imageAt base) (routine := Routine.parent) scan
    (checkStraightLine_permitted scan_checked)
  have branchPC : scanned.pc = base + 460#64 := by rw [effect.pc, calculated.pc, BitVec.add_assoc]; rfl
  have zero : scanned.readReg64 .x9 = 0#64 ↔ onCurve (coordinateValue .x c.cpu) (coordinateValue .y c.cpu) = true := by
    rw [effect.difference, mask_zero]
    change slotWords s .temporary = readLimbs s.mem s.sp ↔ _
    have rhsSlot : readLimbs s.mem s.sp = slotWords s .localX := by
      simp only [slotWords, slotArea, slotBuffer, regionSlice, localsRegion, Slot.owner, Slot.offset, BitVec.add_zero]
    rw [rhsSlot, ← words_value_injective.eq_iff, calculated.square, calculated.rhs, ← check_montgomery]
    simp
  exact ⟨seen, scannedTrace, scanEngine, branchPC, effect.code, effect.memory, zero, scan.event_count, scan.decoded_events⟩

def selectEvents (pc sp : BitVec 64) (curve : Bool) : List InstructionObservation :=
  if curve then [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩]
  else [⟨pc, pc + 8#64, sp, sp, []⟩]

private theorem branch_observed (s : State) :
    instructionObservation compareResult s =
      ⟨s.pc, s.pc + (if s.readReg64 .x9 = 0#64 then 4#64 else 8#64), s.sp, s.sp, []⟩ := by
  unfold instructionObservation
  rw [show Arm64.execInstWithSvc Arm64.noSyscalls compareResult s = _
    from compare_result_effect s]
  rfl

private theorem success_observed (s : State) :
    instructionObservation successStatus s = ⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩ := by
  unfold instructionObservation
  rw [show Arm64.execInstWithSvc Arm64.noSyscalls successStatus s = _ from success_effect s]
  rfl

theorem select_status {base : BitVec 64} {c : Invocation base} {scanned : State} (scanEngine : Engine c scanned)
    (branchPC : scanned.pc = base + 460#64) (scanCode : scanned.readReg64 .x0 = 5#64)
    (zero : scanned.readReg64 .x9 = 0#64 ↔ onCurve (coordinateValue .x c.cpu) (coordinateValue .y c.cpu) = true) :
    ∃ events t, LinkedExecution (imageAt base) scanned events t ∧ CurveResult c scanned t ∧ events.length ≤ 2 ∧
      events = selectEvents scanned.pc scanned.sp (onCurve (coordinateValue .x c.cpu) (coordinateValue .y c.cpu)) := by
  let branched := runDecoded [compareResult] scanned
  have branchEffect : branched = scanned.setPC (scanned.pc + if scanned.readReg64 .x9 = 0#64 then 4#64 else 8#64) :=
    compare_result_effect scanned
  have branchedRegs : EngineRegisters scanned branched := by
    rw [branchEffect]
    exact ⟨rfl, rfl, rfl, rfl, scanEngine.active⟩
  have branchMem : branched.mem = scanned.mem := by rw [branchEffect]; rfl
  have branchEngine := engine_after_read scanEngine branchedRegs branchMem
  obtain ⟨jump, take⟩ := fragment_replay compare_checked branchPC (scanEngine.code .parent) branchEngine.active
  have branchTrace := replay_linked (imageAt := imageAt base) (routine := Routine.parent) take
    (checkStraightLine_permitted compare_checked)
  have branchCode : branched.readReg64 .x0 = 5#64 := by
    rw [branchEffect]
    exact scanCode
  by_cases equal : scanned.readReg64 .x9 = 0#64
  · let t := runDecoded [successStatus] branched
    have taken : branched.pc = base + 464#64 := by rw [branchEffect, if_pos equal, branchPC, BitVec.add_assoc]; rfl
    have wrote : t = (branched.writeReg64 .x0 0#64).advancePC := success_effect branched
    have same : EngineRegisters branched t := by
      rw [wrote]
      constructor <;> simp [Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x28, branchEngine.active]
    have mem : t.mem = branched.mem := by rw [wrote]; rfl
    have scope := engine_after_read branchEngine same mem
    obtain ⟨ok, finish⟩ := fragment_replay finish_image.2 taken (branchEngine.code .parent) scope.active
    have finishTrace := replay_linked (imageAt := imageAt base) (routine := Routine.parent) finish
      (checkStraightLine_permitted finish_image.2)
    have success : t.readReg64 .x0 = 0#64 := by
      rw [wrote]
      simp [Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.writeReg64,
        Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0]
    have pcAfter : t.pc = base + 468#64 := by
      rw [wrote]
      change branched.pc + 4#64 = _
      rw [taken, BitVec.add_assoc]
      rfl
    refine ⟨jump ++ ok, t, branchTrace.append finishTrace,
      ⟨scope, pcAfter, by simpa only [zero.mp equal, if_true] using success, mem.trans branchMem⟩, by rw [List.length_append, take.event_count, finish.event_count]; decide +revert, ?_⟩
    rw [take.decoded_events, finish.decoded_events]
    simp only [selectEvents, zero.mp equal, if_true, decodedEvents, branch_observed, success_observed, if_pos equal,
      List.cons_append, List.nil_append]
    rw [branchEffect, if_pos equal]
    simp only [Arm64.State.setPC, BitVec.add_assoc]
    rfl
  · have site : branched.pc = base + 468#64 := by rw [branchEffect, if_neg equal, branchPC, BitVec.add_assoc]; rfl
    refine ⟨jump, branched, branchTrace,
      ⟨branchEngine, site, by rw [if_neg (fun h => equal (zero.mpr h))]; exact branchCode, branchMem⟩, by rw [take.event_count]; decide +revert, ?_⟩
    rw [take.decoded_events]
    simp only [selectEvents, if_neg (fun h => equal (zero.mpr h)), decodedEvents, branch_observed, if_neg equal]

theorem compare_coordinates {base : BitVec 64} {c : Invocation base} {s : State} (calculated : Computed c s) :
    ∃ events t, LinkedExecution (imageAt base) s events t ∧ CurveResult c s t ∧ events.length ≤ 16 := by
  obtain ⟨first, scanned, engine, pc, code, memory, comparison, aCount, _⟩ := scan_coordinates calculated
  obtain ⟨last, t, branched, result, bCount, _⟩ := select_status engine pc code comparison
  exact ⟨first ++ last, t, scanned.append branched, ⟨result.engine, result.pc, result.status, result.memory.trans memory⟩, by rw [List.length_append, aCount]; omega⟩

end Crypto.P256.PointLoad.ARM64
