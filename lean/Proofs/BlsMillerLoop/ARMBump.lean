import Proofs.BlsMillerLoop.ARMArguments
import Proofs.BlsMillerLoop.Counters

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add addWithCarry64_sub)
open Crypto.Poly1305.ARM64 (addImm)

theorem bumped (s : Arm64.State) :
    let u := runDecoded bump s
    u.readReg64 .x25 = s.readReg64 .x25 + 576#64 ∧
      u.readReg64 .x26 = s.readReg64 .x26 - 1#64 ∧
      u.pstate.z = (u.readReg64 .x26 == 0#64) ∧ u.pc = s.pc + 8#64 ∧
      u.sp = s.sp ∧ u.mem = s.mem ∧ u.status = s.status := by
  have sub (x : Word) : (AddWithCarry64 x 0xfffffffffffffffe#64 true).1 = x - 1#64 :=
    addWithCarry64_sub x 1#64
  have zero (x : Word) : (AddWithCarry64 x 0xfffffffffffffffe#64 true).2.z = (x - 1#64 == 0#64) := by
    change ((AddWithCarry64 x 0xfffffffffffffffe#64 true).1 == 0#64) = _
    rw [sub]
  simp (config := {decide := true}) [runDecoded,bump,addImm,execInstWithSvc,execAddSubImm,
    evalAddSub,State.advancePC,State.setPState,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,RegFile.read,RegFile.write,addWithCarry64_add,sub,zero,BitVec.add_assoc]

theorem next_row {s : Arm64.State} {b : Buffers} {i : Nat} (v : b.Valid) (hi : i < b.count)
    (row : s.readReg64 .x25 = b.row i) (left : s.readReg64 .x26 = BitVec.ofNat 64 (b.count - i)) :
    let u := runDecoded bump s
    u.readReg64 .x25 = b.row (i+1) ∧ u.readReg64 .x26 = BitVec.ofNat 64 (b.count - (i+1)) ∧
      (ConditionHolds .NE u.pstate = true ↔ i+1 < b.count) := by
  obtain ⟨p,q,z,_⟩ := bumped s
  dsimp only
  rw [p,row,b.row_next,q,left,remaining_decrement hi]
  refine ⟨rfl,rfl,?_⟩
  rw [ConditionHolds,z,q,left]
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq,remaining_zero_iff v hi]
  omega

#print axioms bumped
#print axioms next_row

end Crypto.BlsMillerLoop.ARM64
