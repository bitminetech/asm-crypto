import Proofs.P256PointLoad.ARMEngine

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (Instr State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation canRead_cells_eq
  caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.P256.ModAdd.ARM64 (ReadBlock readLimbs)
open Crypto.Kzg.FrFromDigest (digestWords digest_words_value)
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

theorem engine_start {base : BitVec 64} (c : Invocation base) :
    ∃ events, LinkedExecution (imageAt base) c.cpu events (tagDispatch c.cpu) ∧ Engine c (tagDispatch c.cpu) ∧ events.length = tagPrefix.length ∧ events = decodedEvents tagPrefix c.cpu := by
  have view := started c
  have site : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.entry
  obtain ⟨events, raw⟩ := fragment_replay tag_prefix_checked site c.callerCode view.running
  have replay := replay_linked (imageAt := imageAt base) (routine := Routine.parent) raw
    (checkStraightLine_permitted tag_prefix_checked)
  refine ⟨events, replay, ⟨view.input, view.output, view.pool, view.stack, view.work, started_constants c view,
    view.running, ?_, ?_, ?_⟩, raw.event_count, raw.decoded_events⟩
  · intro routine
    cases routine with
    | parent => exact replay.keeps_code c.callerCode
    | arithmetic operation => exact replay.keeps_code (c.calleeCode operation)
  · intro region member
    exact started_preserves_shared c member view
  · intro p _
    rw [view.memory]

theorem engine_coordinate_grants {base : BitVec 64} {c : Invocation base} {s : State} (engine : Engine c s)
    (offset : BitVec 12) (fits : offset.toNat + 32 ≤ 65) : coordinateGrants s offset := by
  have inputShared : inputAt c.cpu ∈ protectedInputs base c.cpu := by simp [protectedInputs]
  have read (p : BitVec 64) (inside : (inputAt c.cpu).Contains p) : s.mem.canRead p 1 = true := by
    have matchingCells : ∀ i < 1, s.mem.cells (p + BitVec.ofNat 64 i) = c.cpu.mem.cells (p + BitVec.ofNat 64 i) := by
      intro i bound
      have zero : i = 0 := by omega
      subst i
      simpa using engine.shared _ inputShared p inside
    rw [canRead_cells_eq _ _ _ 1 matchingCells]
    exact c.input.read p inside
  have window (limb : Nat) (span : limb + 8 ≤ 32) :=
    caller_region_read _ _ c.input.valid read (offset.toNat + limb) 8 (by change offset.toNat + limb + 8 ≤ 65; omega)
  unfold coordinateGrants
  rw [engine.input, BitVec.zeroExtend_eq_setWidth, ← BitVec.ofNat_toNat]
  exact ⟨by simpa using window 0 (by decide),
    by simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using window 8 (by decide),
    by simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using window 16 (by decide),
    by simpa only [BitVec.ofNat_add, ← BitVec.add_assoc] using window 24 (by decide)⟩

theorem engine_modulus_grants {base : BitVec 64} {c : Invocation base} {s : State} (engine : Engine c s) :
    modulusGrants s := by
  have window (offset : Nat) (fits : offset + 8 ≤ 304) :
      s.mem.canRead (s.readReg64 .x28 + BitVec.ofNat 64 offset) 8 = true :=
    caller_region_read s.mem (poolRegion s) engine.work.constants.valid engine.work.constants.read offset 8 fits
  exact ⟨by simpa using window 0 (by decide), window 8 (by decide), window 16 (by decide), window 24 (by decide)⟩

inductive Coordinate where
  | x | y
  deriving DecidableEq

def keyOffset : Coordinate → Nat
  | .x => 1
  | .y => 33

def checkOffset : Coordinate → Nat
  | .x => 60
  | .y => 128

def storeOffset : Coordinate → Nat
  | .x => 116
  | .y => 188

def stackOffset : Coordinate → Nat
  | .x => 0
  | .y => 32

def coordinatesCode : Coordinate → List Instr
  | .x => checkX
  | .y => checkY

def nativeCoordinate (axis : Coordinate) (s : State) : State := runDecoded (coordinatesCode axis) s

def coordinateValue (axis : Coordinate) (s : State) : Nat :=
  (digestWords s.mem ((inputAt s).base + BitVec.ofNat 64 (keyOffset axis))).value

theorem canonical_value {base : BitVec 64} {c : Invocation base} {s : State} (engine : Engine c s) (axis : Coordinate) :
    isCanonical s (BitVec.ofNat 12 (keyOffset axis)) ↔ coordinateValue axis c.cpu < PointLoad.prime := by
  have same := engine.shared (inputAt c.cpu) (by simp [protectedInputs])
  have fits : keyOffset axis + 32 ≤ 65 := by cases axis <;> decide
  have coordinate := read_be_limbs_on c.input.valid same (keyOffset axis) fits
  have modulus : (modulusWordsAt s).value = PointLoad.prime := engine.constants.prime
  have extend : (BitVec.ofNat 12 (keyOffset axis)).zeroExtend 64 = BitVec.ofNat 64 (keyOffset axis) := by
    cases axis <;> rfl
  unfold isCanonical coordinateValue
  rw [modulus, engine.input, extend, coordinate]

theorem coordinates_values (s : State) : coordinates (bytesAt s.mem (inputAt s).base) =
    (coordinateValue .x s, coordinateValue .y s) := by
  rw [coordinates_at]
  rfl

private theorem check_fragment (axis : Coordinate) :
    checkStraightLine codeImage (checkOffset axis) (coordinatesCode axis) = true := by
  cases axis
  · exact check_x_image
  · exact check_y_image

structure CoordinateStep {base : BitVec 64} (c : Invocation base) (axis : Coordinate) (s : State) : Prop where
  pc : s.pc = base + (if coordinateValue axis c.cpu < PointLoad.prime then BitVec.ofNat 64 (storeOffset axis) else 468#64)
  value : (limbs s).value = coordinateValue axis c.cpu
  engine : Engine c s

theorem coordinate_step {base : BitVec 64} {c : Invocation base} {s : State} (pre : Engine c s) (axis : Coordinate)
    (start : s.pc = base + BitVec.ofNat 64 (checkOffset axis)) :
    ∃ events, LinkedExecution (imageAt base) s events (nativeCoordinate axis s) ∧
      CoordinateStep c axis (nativeCoordinate axis s) ∧ events.length = (coordinatesCode axis).length ∧ events = decodedEvents (coordinatesCode axis) s := by
  have fit : (BitVec.ofNat 12 (keyOffset axis)).toNat + 32 ≤ 65 := by cases axis <;> decide
  have grants := engine_coordinate_grants pre (BitVec.ofNat 12 (keyOffset axis)) fit
  have pool := engine_modulus_grants pre
  have canonical := canonical_value pre axis
  have same := pre.shared (inputAt c.cpu) (by simp [protectedInputs])
  have width : keyOffset axis + 32 ≤ (inputAt c.cpu).bytes := by cases axis <;> change _ ≤ 65 <;> decide
  have immutable := read_be_limbs_on c.input.valid same (keyOffset axis) width
  have bridge (next reject : BitVec 64) (view : CheckedCoordinate (BitVec.ofNat 12 (keyOffset axis)) s (nativeCoordinate axis s) next reject)
      (successPC : BitVec.ofNat 64 (checkOffset axis) + next = BitVec.ofNat 64 (storeOffset axis))
      (failurePC : BitVec.ofNat 64 (checkOffset axis) + reject = 468#64) :
      ∃ events, LinkedExecution (imageAt base) s events (nativeCoordinate axis s) ∧ CoordinateStep c axis (nativeCoordinate axis s) ∧ events.length = (coordinatesCode axis).length ∧ events = decodedEvents (coordinatesCode axis) s := by
    have running := view.status.trans pre.active
    have registers : EngineRegisters s (nativeCoordinate axis s) := ⟨view.input, view.output, view.pool, view.stack, running⟩
    obtain ⟨events, replay⟩ := fragment_replay (check_fragment axis) start (pre.code .parent) running
    have execution := replay_linked (imageAt := imageAt base) (routine := Routine.parent) replay
      (checkStraightLine_permitted (check_fragment axis))
    refine ⟨events, execution, ⟨?_, ?_, engine_after_read pre registers view.memory⟩, replay.event_count, replay.decoded_events⟩
    · rw [view.pc, start]
      by_cases good : isCanonical s (BitVec.ofNat 12 (keyOffset axis))
      · rw [if_pos good, if_pos (canonical.mp good), BitVec.add_assoc, successPC]
      · rw [if_neg good, if_neg (fun h => good (canonical.mpr h)), BitVec.add_assoc, failurePC]
    · have extend : (BitVec.ofNat 12 (keyOffset axis)).zeroExtend 64 = BitVec.ofNat 64 (keyOffset axis) := by
        cases axis <;> rfl
      rw [view.result, pre.input, extend, immutable]
      rfl
  cases axis with
  | x => exact bridge 56#64 408#64 (check_x_effect s grants pool) (by decide) (by decide)
  | y => exact bridge 60#64 340#64 (check_y_effect s grants pool) (by decide) (by decide)

end Crypto.P256.PointLoad.ARM64
