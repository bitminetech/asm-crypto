import Proofs.BlsHashToG2Point.ARMCode
import Proofs.BlsFp2Sqrt.ARMBranch
import Proofs.BlsHashToG2Point.ARMArguments

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000

namespace Crypto.BlsHashToG2Point.ARM64

open Arm64 (State Instr)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt routineImage)
open Crypto.BlsFp2Sqrt.ARM64 (compare_branch_state)

def statusOffset (second : Bool) : Nat := if second then 156 else 140

def statusBranch (second : Bool) : Instr :=
  .cbz .W64 true .x0 (if second then 64 else 80)

theorem status_decode (second : Bool) :
    decodeAt (routineImage arm64Instructions) (statusOffset second) = some (statusBranch second) := by
  cases second <;> decide +kernel

def nextOffset (second ok : Bool) : Nat := if ok then statusOffset second + 4 else 220

theorem route_status (base : Address) (second ok : Bool) (s : State)
    (pc : s.pc = base + BitVec.ofNat 64 (statusOffset second))
    (status : s.readReg64 .x0 = if ok then 0#64 else 10#64) :
    execute (statusBranch second) s = s.setPC (base + BitVec.ofNat 64 (nextOffset second ok)) := by
  rw [statusBranch, compare_branch_state, status]
  cases ok <;> cases second <;>
    simp [nextOffset, State.advancePC, State.setPC, pc, statusOffset, BitVec.add_assoc]

#print axioms status_decode
#print axioms route_status

end Crypto.BlsHashToG2Point.ARM64
