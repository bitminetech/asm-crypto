import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMPointSetup
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Pointers

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 23000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported

open Crypto.Baseline (Address)

structure CallSetup (s u : State) (len : Nat) (input output : Address) : Prop where
  pc : u.pc = s.pc + BitVec.ofNat 64 len
  stack : u.sp = s.sp
  first : u.readReg64 .x0 = input
  second : u.readReg64 .x1 = output
  unchanged : u.mem = s.mem
  status : u.status = s.status
  saved0 : u.readReg64 .x19 = s.readReg64 .x19
  saved1 : u.readReg64 .x20 = s.readReg64 .x20
  saved2 : u.readReg64 .x21 = s.readReg64 .x21
  saved3 : u.readReg64 .x22 = s.readReg64 .x22
  saved4 : u.readReg64 .x23 = s.readReg64 .x23
  saved5 : u.readReg64 .x24 = s.readReg64 .x24
  saved6 : u.readReg64 .x25 = s.readReg64 .x25
  saved7 : u.readReg64 .x26 = s.readReg64 .x26
  saved8 : u.readReg64 .x27 = s.readReg64 .x27
  saved9 : u.readReg64 .x28 = s.readReg64 .x28

theorem indicesArgs_effect (s : State) (b : Buffers)
    (place : s.readReg64 .x24 = b.request.base)
    (ptr : s.readReg64 .x21 = b.cellIndices.data) :
    CallSetup s (runDecoded indicesArgs s) 8 b.cellIndices.data (b.request.base + 16#64) := by
  rw [indicesArgs_bytes]
  constructor
  all_goals simp (config := {decide := true}) [State.readReg64,RegFile.read] at place ptr
  all_goals simp (config := {decide := true}) [indicesArgsOps,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,ptr,place,execLogicalShift,evalLogical,shiftVal,shift64]

theorem encodeArgs_effect (s : State) (b : Buffers)
    (place : s.readReg64 .x24 = b.request.base)
    (ptr : s.readReg64 .x25 = b.challenge) :
    CallSetup s (runDecoded encodeArgs s) 8 b.field.base (b.challenge) := by
  rw [encodeArgs_bytes]
  constructor
  all_goals simp (config := {decide := true}) [State.readReg64,RegFile.read] at place ptr
  all_goals simp (config := {decide := true}) [encodeArgsOps,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,ptr,place,b.field_base]

theorem parseArgs_effect (s : State) (b : Buffers) (base : Address) (i : Nat)
    (place : s.readReg64 .x24 = b.request.base)
    (ptr : s.readReg64 .x22 = b.cells.data)
    (cursor : s.readReg64 .x28 = BitVec.ofNat 64 i)
    (pc : s.pc = base + 336#64) :
    CallSetup s (runDecoded parseArgs s) 12 (b.cells.item 2048 i).base (base + BitVec.ofInt 64 arm64CountDelta) ∧
      (runDecoded parseArgs s).readReg64 .x2 = b.values.base := by
  rw [parseArgs_bytes]
  have address : b.cells.data + (BitVec.ofNat 64 i <<< 11) = (b.cells.item 2048 i).base :=
    b.cells.shifted i 11
  refine ⟨?_,?_⟩
  constructor
  all_goals simp (config := {decide := true}) [State.readReg64,RegFile.read] at place ptr cursor
  all_goals simp (config := {decide := true}) [parseArgsOps,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,ptr,place,execAddSubShift,shiftVal,shift64,
    cursor,address,b.values_base,arm64CountDelta,pc]

#print axioms indicesArgs_effect
#print axioms encodeArgs_effect
#print axioms parseArgs_effect
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
