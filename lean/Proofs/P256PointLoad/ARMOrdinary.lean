import Proofs.P256PointLoad.ARMCurveResult
import Proofs.P256PointLoad.ARMRangeResult
import Proofs.P256PointLoad.ARMReferenceView

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted localInstruction)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside stackRegion_slice)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 13000
set_option maxHeartbeats 8000000

structure OrdinaryReturn {base : BitVec 64} (c : Invocation base) (out : State) : Prop where
  restored : Restored c.cpu out
  running : out.status = .Running
  frame : KeepsShared c out
  result : match reference (initialKey c.cpu) with
    | none => out.readReg64 .x0 = 5#64
    | some expected => out.readReg64 .x0 = 0#64 ∧ outputPoint out (outputAt c.cpu).base = expected

private theorem output_point {base : BitVec 64} {c : Invocation base} {s t : State}
    (calculated : Computed c s) (memory : t.mem = s.mem) :
    outputPoint t (outputAt c.cpu).base =
      fieldBytes (coordinateValue .x c.cpu) ++ fieldBytes (coordinateValue .y c.cpu) ++ fieldBytes 1 := by
  have slotOutput (slot : Slot) (held : slot.owner = .output) :
      (slotArea s slot).base = (outputAt c.cpu).base + BitVec.ofNat 64 slot.offset := by
    unfold slotArea
    rw [held]
    simp [slotBuffer, regionSlice, resultRegion, calculated.engine.output]
  have x := slotOutput .pointX rfl
  have y := slotOutput .pointY rfl
  have z := slotOutput .pointZ rfl
  simp only [Slot.offset, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at x y z
  have xValue : (readLimbs s.mem (outputAt c.cpu).base).value = montgomery (coordinateValue .x c.cpu) := by
    rw [← x]
    exact calculated.x
  have yValue : (readLimbs s.mem ((outputAt c.cpu).base + 32#64)).value = montgomery (coordinateValue .y c.cpu) := by
    rw [← y]
    exact calculated.y
  have zValue : (readLimbs s.mem ((outputAt c.cpu).base + 64#64)).value = montgomery 1 := by
    rw [← z]
    exact calculated.z
  simp only [outputPoint, memory, xValue, yValue, zValue, field_bytes]

theorem serial {base : BitVec 64} (c : Invocation base) :
    ∃ events out, LinkedExecution (imageAt base) c.cpu events out ∧ OrdinaryReturn c out ∧ events.length ≤ 2200 := by
  by_cases tag : validTag c.cpu
  · by_cases ranges : coordinateValue .x c.cpu < prime ∧ coordinateValue .y c.cpu < prime
    · obtain ⟨first, opened, parsedState, parsedCount, _⟩ := parse_accepted c tag ranges.1 ranges.2
      obtain ⟨arithmetic, _, ranArithmetic, calculated, mathCount⟩ := compute_coordinates parsedState ranges.1 ranges.2
      obtain ⟨compare, finished, compared, judgement, cmpCount⟩ := compare_coordinates calculated
      obtain ⟨returnEvents, returned, effect, caller, retCount, _⟩ := restore_caller judgement.engine judgement.pc
      have shared : KeepsShared c (runDecoded leave finished) := by
        intro region member p within
        rw [effect.memory]
        exact judgement.engine.shared region member p within
      refine ⟨first ++ arithmetic ++ compare ++ returnEvents, _,
        (((opened.append ranArithmetic).append compared).append returned), ⟨caller, effect.running, shared, ?_⟩, ?_⟩
      · rw [reference_at]
        by_cases curve : onCurve (coordinateValue .x c.cpu) (coordinateValue .y c.cpu) = true
        · have status := effect.code.trans (by simpa only [curve, if_true] using judgement.status)
          rw [if_pos ⟨tag, ranges.1, ranges.2, curve⟩]
          exact ⟨status, output_point calculated (effect.memory.trans judgement.memory)⟩
        · have status := effect.code.trans (judgement.status.trans (if_neg curve))
          rw [if_neg (fun h => curve h.2.2.2)]
          exact status
      · have cap : leave.length ≤ 9 := by decide +kernel
        simp only [List.length_append, retCount]
        omega
    · obtain ⟨events, out, check, caller, live, status, shared, count⟩ := reject_coordinate c tag (by
        by_cases x : coordinateValue .x c.cpu < prime
        · exact .inr fun y => ranges ⟨x, y⟩
        · exact .inl x)
      refine ⟨events, out, check, ⟨caller, live, shared, ?_⟩, by omega⟩
      rw [reference_at, if_neg (fun h => ranges ⟨h.2.1, h.2.2.1⟩)]
      exact status
  · obtain ⟨events, out, path, rejected, referenceResult⟩ := bad_tag_replay c.cpu (invocation_tag_memory c)
      c.entry c.live c.callerCode tag
    have permitted : (tagPrefix ++ leave).all localInstruction = true := by
      rw [List.all_append, checkStraightLine_permitted tag_prefix_checked, checkStraightLine_permitted return_checked]
      rfl
    have run := replay_linked (imageAt := imageAt base) (routine := Routine.parent) path permitted
    have shared : KeepsShared c out := by
      intro region member p held
      apply rejected.outside
      intro saved
      have savedPart : savedRegion c.cpu = regionSlice (stackAt c.cpu) 128 96 := by
        rw [stackAt, stackRegion_slice _ _ _ _ (by decide)]
        rfl
      rw [savedPart] at saved
      have within := regionSlice_inside _ 128 96 c.localWrites.valid (by change 128 + 96 ≤ 224; decide) p saved
      exact c.stackShared region member p ⟨within, held⟩
    refine ⟨events, out, run, ⟨⟨rejected.pc, rejected.stack, rejected.saved⟩, rejected.running, shared, ?_⟩, by rw [path.event_count]; decide +revert⟩
    rw [show reference (initialKey c.cpu) = none from referenceResult]
    exact rejected.statusCode

end Crypto.P256.PointLoad.ARM64
