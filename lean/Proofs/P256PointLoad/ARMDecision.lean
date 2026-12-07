import Proofs.P256PointLoad.ARMCheck
import Proofs.KzgFrFromBytes.ARMTail

namespace Crypto.P256.PointLoad.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Kzg.FrFromBytes.ARM64 (statusState status_effect)
open Crypto.Kzg.FrFromDigest (digestWords)

set_option maxRecDepth 10000
set_option maxHeartbeats 2700000

abbrev isCanonical (s : State) (offset : BitVec 12) : Prop :=
  (digestWords s.mem (s.readReg64 .x20 + offset.zeroExtend 64)).value < (modulusWordsAt s).value

theorem branch_condition {offset : BitVec 12} {s t : State}
    (view : CoordinateCheck offset s t) :
    t.pstate.c = (if isCanonical s offset then false else true) := by
  have comparison : t.pstate.c = false ↔ isCanonical s offset := by
    unfold isCanonical
    rw [← view.value]
    exact view.carry
  by_cases accepted : isCanonical s offset
  · exact (comparison.mpr accepted).trans (if_pos accepted).symm
  · have flag : t.pstate.c = true := Bool.eq_true_of_not_eq_false (fun h => accepted (comparison.mp h))
    exact flag.trans (if_neg accepted).symm

structure CheckedCoordinate (offset : BitVec 12) (s t : State) (next reject : BitVec 64) : Prop where
  pc : t.pc = s.pc + if isCanonical s offset then next else reject
  result : limbs t = digestWords s.mem (s.readReg64 .x20 + offset.zeroExtend 64)
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  status : t.status = s.status
  pool : t.readReg64 .x28 = s.readReg64 .x28
  output : t.readReg64 .x19 = s.readReg64 .x19
  input : t.readReg64 .x20 = s.readReg64 .x20

private theorem complete_x {s t : State} (effect : CoordinateCheck 1 s t) :
    CheckedCoordinate 1 s (runDecoded [xReject] t) 56#64 408#64 := by
  rw [xReject, reject_if_carry]
  refine ⟨?_, effect.value, effect.memory, effect.stack, effect.running, effect.pool, effect.output, effect.input⟩
  change t.pc + (if t.pstate.c then 356#64 else 4#64) = _
  rw [effect.pc, branch_condition effect]
  by_cases small : isCanonical s 1 <;> simp only [small, if_true, if_false, Bool.true_eq, Bool.false_eq_true, BitVec.add_assoc]
  all_goals rfl

private theorem complete_y {s t : State} (effect : CoordinateCheck 33 s t) :
    CheckedCoordinate 33 s (runDecoded [yReject] (statusState t 5)) 60#64 340#64 := by
  rw [yReject, reject_if_carry]
  have words : limbs (statusState t 5) = limbs t := by
    simp [limbs, statusState, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
      Arm64.Reg.x12]
  refine ⟨?_, words.trans effect.value, effect.memory, effect.stack, effect.running, ?_, ?_, ?_⟩
  · change t.pc + 4#64 + (if t.pstate.c then 284#64 else 4#64) = _
    rw [effect.pc, branch_condition effect]
    by_cases small : isCanonical s 33 <;> simp only [small, if_true, if_false, Bool.true_eq, Bool.false_eq_true, BitVec.add_assoc]
    all_goals rfl
  · simpa [statusState, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x28] using effect.pool
  · simpa [statusState, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x19] using effect.output
  · simpa [statusState, Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x20] using effect.input

theorem check_x_effect (s : State) (coord : coordinateGrants s 1) (pool : modulusGrants s) :
    CheckedCoordinate 1 s (runDecoded checkX s) 56#64 408#64 := by
  rw [checkX, run_append]
  exact complete_x (check_core_effect s 1 coord pool)

theorem check_y_effect (s : State) (coord : coordinateGrants s 33) (pool : modulusGrants s) :
    CheckedCoordinate 33 s (runDecoded checkY s) 60#64 340#64 := by
  let middle := runDecoded (checkCore 33) s
  unfold checkY
  rw [run_append]
  change CheckedCoordinate 33 s (runDecoded [yReject] (runDecoded [.moveWide .W64 .MOVZ .x0 5 0] middle)) 60#64 340#64
  rw [status_effect]
  exact complete_y (check_core_effect s 33 coord pool)

end Crypto.P256.PointLoad.ARM64
