import Proofs.P256PointLoad.ARMLoadCoordinates

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def storedCoordinate (axis : Coordinate) (s : State) : State :=
  runDecoded (storeCoordinate (BitVec.ofNat 12 (stackOffset axis))) s

def storedAddress (axis : Coordinate) (s : State) : BitVec 64 :=
  s.sp + BitVec.ofNat 64 (stackOffset axis)

theorem store_checked (axis : Coordinate) :
    checkStraightLine codeImage (storeOffset axis) (storeCoordinate (BitVec.ofNat 12 (stackOffset axis))) = true := by
  cases axis
  · exact store_x_image
  · exact store_y_image

private theorem store_write_fits (axis : Coordinate) : writeFits (.stack (BitVec.ofNat 12 (stackOffset axis))) := by
  cases axis <;> decide

structure StoredStep {base : BitVec 64} (c : Invocation base) (axis : Coordinate) (s t : State) : Prop where
  memory : t.mem = writeLimbs s.mem (storedAddress axis s) (limbs s)
  pc : t.pc = base + BitVec.ofNat 64 (storeOffset axis + 12)
  stack : t.sp = s.sp
  limb : readLimbs t.mem (storedAddress axis t) = limbs s
  engine : Engine c t

theorem stored_step {base : BitVec 64} {c : Invocation base} {s : State}
    (state : Engine c s) (axis : Coordinate) (entry : s.pc = base + BitVec.ofNat 64 (storeOffset axis)) :
    ∃ events, LinkedExecution (imageAt base) s events (storedCoordinate axis s) ∧ StoredStep c axis s (storedCoordinate axis s) ∧
      events.length = 3 ∧ events = decodedEvents (storeCoordinate (BitVec.ofNat 12 (stackOffset axis))) s := by
  let offset := BitVec.ofNat 12 (stackOffset axis)
  let t := storedCoordinate axis s
  have grant := write_argument s state.work (.stack offset) (store_write_fits axis)
  have granted : slotsWritable s offset := ⟨grant.first, grant.second, grant.third, grant.fourth⟩
  have effect := store_effect s offset granted
  have registers : EngineRegisters s t := ⟨effect.input, effect.output, effect.pool, effect.stack, effect.running.trans state.active⟩
  obtain ⟨events, replay⟩ := fragment_replay (store_checked axis) entry (state.code .parent) registers.running
  have observed := replay_linked (imageAt := imageAt base) (routine := Routine.parent) replay
    (checkStraightLine_permitted (store_checked axis))
  have address : storage s offset = storedAddress axis s := by
    cases axis <;> rfl
  have outMem : t.mem = writeLimbs s.mem (storedAddress axis s) (limbs s) := effect.memory.trans (congrArg (fun p => writeLimbs s.mem p (limbs s)) address)
  have stack : t.sp = s.sp := effect.stack
  have outAddress : storedAddress axis t = storedAddress axis s := by simp [storedAddress, stack]
  have scope := engine_after_write state (destination c state (.stack offset) (store_write_fits axis)) observed registers _ effect.memory
  refine ⟨events, observed, ⟨outMem, ?_, stack, ?_, scope⟩, replay.event_count, replay.decoded_events⟩
  · have moved : t.pc = s.pc + 12#64 := effect.pc
    rw [moved, entry, BitVec.add_assoc, BitVec.ofNat_add]
  · rw [outMem, outAddress, read_written_limbs]

structure Parsed {base : BitVec 64} (c : Invocation base) (s : State) : Prop where
  pc : s.pc = base + 200#64
  x : (readLimbs s.mem s.sp).value = coordinateValue .x c.cpu
  y : (readLimbs s.mem (s.sp + 32#64)).value = coordinateValue .y c.cpu
  engine : Engine c s

def parsed (s : State) : State :=
  storedCoordinate .y (nativeCoordinate .y (storedCoordinate .x (nativeCoordinate .x (tagDispatch s))))

def parsingEvents (s : State) : List InstructionObservation :=
  let start := tagDispatch s
  let xTest := nativeCoordinate .x start
  let xStored := storedCoordinate .x xTest
  let yTest := nativeCoordinate .y xStored
  decodedEvents tagPrefix s ++ decodedEvents checkX start ++ decodedEvents (storeCoordinate 0) xTest ++
    decodedEvents checkY xStored ++ decodedEvents (storeCoordinate 32) yTest

theorem parse_accepted {base : BitVec 64} (c : Invocation base) (tag : validTag c.cpu)
    (xBound : coordinateValue .x c.cpu < PointLoad.prime) (yBound : coordinateValue .y c.cpu < PointLoad.prime) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (parsed c.cpu) ∧ Parsed c (parsed c.cpu) ∧ events.length ≤ 50 ∧ events = parsingEvents c.cpu := by
  let start := tagDispatch c.cpu
  let xTest := nativeCoordinate .x start
  let xStored := storedCoordinate .x xTest
  let yTest := nativeCoordinate .y xStored
  let yStored := storedCoordinate .y yTest
  obtain ⟨openEvents, opened, live, openedCount, openedObs⟩ := engine_start c
  have startPC : start.pc = base + BitVec.ofNat 64 (checkOffset .x) := by
    have condition := (started c).pc
    rw [if_pos tag] at condition
    exact condition
  obtain ⟨xEvents, xTrace, xChecked, xCount, xObs⟩ := coordinate_step live .x startPC
  have xPC : xTest.pc = base + BitVec.ofNat 64 (storeOffset .x) := by
    have condition := xChecked.pc
    rwa [if_pos xBound] at condition
  obtain ⟨firstStored, xStoreTrace, storedX, xStoreCount, xStoreObs⟩ := stored_step xChecked.engine .x xPC
  have src : xStored.pc = base + BitVec.ofNat 64 (checkOffset .y) := storedX.pc
  obtain ⟨yEvents, yTrace, yChecked, yCount, yObs⟩ := coordinate_step storedX.engine .y src
  have yPC : yTest.pc = base + BitVec.ofNat 64 (storeOffset .y) := by
    have condition := yChecked.pc
    rwa [if_pos yBound] at condition
  obtain ⟨secondStored, yStoreTrace, storedY, yStoreCount, yStoreObs⟩ := stored_step yChecked.engine .y yPC
  have valueX : (readLimbs xStored.mem xStored.sp).value = coordinateValue .x c.cpu := by
    have recorded : (readLimbs xStored.mem (storedAddress .x xStored)).value = coordinateValue .x c.cpu :=
      (congrArg Crypto.P256.ModAdd.Words.value storedX.limb).trans xChecked.value
    simpa [storedAddress, stackOffset] using recorded
  have unchangedY : yTest.mem = xStored.mem := by
    have grants := engine_coordinate_grants storedX.engine 33 (by decide)
    exact (check_y_effect xStored grants (engine_modulus_grants storedX.engine)).memory
  have stk : yTest.sp = xStored.sp := yChecked.engine.stack.trans storedX.engine.stack.symm
  have old : (readLimbs yTest.mem yTest.sp).value = coordinateValue .x c.cpu := by
    rw [unchangedY, stk]
    exact valueX
  let regions := localsRegion yTest
  let low := regionSlice regions 0 32
  let high := regionSlice regions 32 32
  have localValid := yChecked.engine.work.localsRead.valid
  have firstValid : low.Valid := regionSlice_valid _ 0 32 localValid (by change 0 + 32 ≤ 128; decide)
  have nextValid : high.Valid := regionSlice_valid _ 32 32 localValid (by change 32 + 32 ≤ 128; decide)
  have apart : high.Disjoint low := fun p hit =>
    regionSlices_disjoint regions 0 32 32 32 localValid (by decide) (by change 32 + 32 ≤ 128; decide) p ⟨hit.2, hit.1⟩
  have kept := kept_limbs yTest.mem high low (limbs yTest) rfl nextValid firstValid apart 0 (by change 0 + 32 ≤ 32; decide)
  have keepsX : (readLimbs yStored.mem yStored.sp).value = coordinateValue .x c.cpu := by
    have stateMem : yStored.mem = writeLimbs yTest.mem (storedAddress .y yTest) (limbs yTest) := storedY.memory
    have stateSP : yStored.sp = yTest.sp := storedY.stack
    rw [stateMem, stateSP, ← old]
    apply congrArg Crypto.P256.ModAdd.Words.value
    simpa [storedAddress, stackOffset, low, high, regions, regionSlice, localsRegion] using kept
  have keepsY : (readLimbs yStored.mem (yStored.sp + 32#64)).value = coordinateValue .y c.cpu :=
    (congrArg Crypto.P256.ModAdd.Words.value storedY.limb).trans yChecked.value
  let trace := (((opened.append xTrace).append xStoreTrace).append yTrace).append yStoreTrace
  refine ⟨(((openEvents ++ xEvents) ++ firstStored) ++ yEvents) ++ secondStored, trace,
    ⟨storedY.pc, keepsX, keepsY, storedY.engine⟩, ?_, ?_⟩
  · rw [List.length_append, List.length_append, List.length_append, List.length_append,
      openedCount, xCount, xStoreCount, yCount, yStoreCount]
    decide +revert
  · exact congrArg₂ List.append
      (congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append openedObs xObs) xStoreObs) yObs)
      yStoreObs

end Crypto.P256.PointLoad.ARM64
