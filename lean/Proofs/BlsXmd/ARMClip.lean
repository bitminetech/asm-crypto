import Proofs.BlsXmd.ARMProgram
import Proofs.BlsXmd.Stream

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State

def remainderBytes (s : CPU) := s.readReg64 .x21 - s.readReg64 .x28

def portion (s : CPU) :=
  if (remainderBytes s).toNat < 32 then remainderBytes s else 32#64

def clipped (s : CPU) :=
  let left := remainderBytes s
  let count := portion s
  let t := ((s.writeReg64 .x12 left).writeReg64 .x9 32#64).setPState
    (AddWithCarry64 left (~~~32#64) true).2
  let t := (t.writeReg64 .x12 count).writeReg64 .x10 (s.readReg64 .x23 + s.readReg64 .x28)
  let t := t.writeReg64 .x11 (s.readReg64 .x22 + 32#64)
  (t.writeReg64 .x28 (s.readReg64 .x28 + count)).setPC (s.pc+28#64)

private theorem carry32 (x : Address) :
    (AddWithCarry64 x 18446744073709551583#64 true).2.c = decide (32 ≤ x.toNat) :=
  carry64_sub_ge x 32#64

theorem clip_step (s : CPU) : runDecoded clip s = clipped s := by
  simp (config := {decide := true}) [clip,constant,cmpReg,plus,sumReg,runDecoded,clipped,portion,
    remainderBytes,execInstWithSvc,execAddSubShift,execMoveWide,execCondSelect,execAddSubImm,
    evalAddSub,shiftVal,shift64,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,Arm64.State.writeReg64,
    Arm64.State.setPState,RegFile.read,RegFile.write,Arm64.State.setPC,Arm64.State.advancePC,ConditionHolds,
    carry32,addWithCarry64_add,addWithCarry64_sub,BitVec.add_assoc]

def tested (s : CPU) :=
  let x := s.readReg64 .x28
  let y := s.readReg64 .x21
  (s.setPState (AddWithCarry64 x (~~~y) true).2).setPC
    (s.pc + if y.toNat ≤ x.toNat then 80#64 else 8#64)

theorem done_step (s : CPU) : runDecoded done s = tested s := by
  simp (config := {decide := true}) [done,cmpReg,runDecoded,tested,execInstWithSvc,
    execAddSubShift,evalAddSub,shiftVal,shift64,Arm64.State.readReg,Arm64.State.readReg64,Arm64.State.writeReg,
    Arm64.State.writeReg64,Arm64.State.setPState,RegFile.read,Arm64.State.setPC,Arm64.State.advancePC,
    ConditionHolds,carry64_sub_ge,BitVec.add_assoc]
  split <;> rfl

theorem portion_eq (s : CPU) (n i : Nat) (valid : n ≤ maxLength) (active : i < rounds n)
    (length : s.readReg64 .x21 = BitVec.ofNat 64 n)
    (progress : s.readReg64 .x28 = BitVec.ofNat 64 (written n i)) :
    portion s = BitVec.ofNat 64 (amount n i) := by
  have atMost : written n i ≤ n := Nat.min_le_left _ _
  have pos := position n i active
  unfold maxLength at valid
  have rem : remainderBytes s = BitVec.ofNat 64 (n-32*i) := by
    rw [remainderBytes,length,progress,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) atMost,pos]
  rw [portion,rem,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),amount]
  split
  next lt => rw [Nat.min_eq_left (by omega)]
  next ge => rw [Nat.min_eq_right (by omega)]

theorem clip_progress (s : CPU) (n i : Nat) (valid : n ≤ maxLength) (active : i < rounds n)
    (length : s.readReg64 .x21 = BitVec.ofNat 64 n)
    (progress : s.readReg64 .x28 = BitVec.ofNat 64 (written n i)) :
    (clipped s).readReg64 .x12 = BitVec.ofNat 64 (amount n i) ∧
    (clipped s).readReg64 .x10 = addr (s.readReg64 .x23) (written n i) ∧
    (clipped s).readReg64 .x11 = s.readReg64 .x22 + 32#64 ∧
    (clipped s).readReg64 .x28 = BitVec.ofNat 64 (written n (i+1)) := by
  have take := portion_eq s n i valid active length progress
  refine ⟨take,?_,rfl,?_⟩
  · change s.readReg64 .x23 + s.readReg64 .x28 = _
    rw [progress];rfl
  · change s.readReg64 .x28 + portion s = _
    rw [progress,take,← BitVec.ofNat_add,copy_count]

theorem continue_pc (s : CPU) (n i : Nat) (valid : n ≤ maxLength)
    (length : s.readReg64 .x21 = BitVec.ofNat 64 n)
    (progress : s.readReg64 .x28 = BitVec.ofNat 64 (written n (i+1))) :
    (tested s).pc = s.pc + if i+1 < rounds n then 8#64 else 80#64 := by
  unfold maxLength at valid
  have small : written n (i+1) ≤ n := Nat.min_le_left _ _
  change s.pc + (if (s.readReg64 .x21).toNat ≤ (s.readReg64 .x28).toNat then 80#64 else 8#64) = _
  rw [length,progress,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2^64),Nat.mod_eq_of_lt (by omega)]
  have := advance_iff n i
  split <;> split <;> first | rfl | omega

#print axioms clip_step
#print axioms done_step
#print axioms portion_eq
#print axioms clip_progress
#print axioms continue_pc

end Crypto.BlsXmd.ARM64
