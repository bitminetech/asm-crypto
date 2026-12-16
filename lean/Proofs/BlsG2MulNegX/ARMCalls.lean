import Proofs.BlsG2MulNegX.ARMCode
import Proofs.HMACSHA256.ARM64Frame
import Proofs.Poly1305.ARM64Linked

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2MulNegX.ARM64
open Arm64 (Instr State)
open Crypto.BlsG2MulNegXImage
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt routineImage localInstruction)

def program := routineImage arm64Instructions

def start : List Instr := saveCode 96#64 ++
  [.logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR .x20 .xzr .x2 .LSL 0,
   .adr false .x1 (BitVec.ofInt 64 (arm64ParameterDelta - 36)),
   .logicalShift .W64 .ORR .x2 .xzr .x19 .LSL 0]

def middle : List Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr .x20 .LSL 0]

def finish := restoreCode 96#64
def mulJump : Instr := .bl (BitVec.ofInt 64 (arm64MulDelta - 44))
def negJump : Instr := .bl (BitVec.ofInt 64 (arm64NegDelta - 56))

theorem checked :
    checkStraightLine program 0 start = true ∧ decodeAt program 44 = some mulJump ∧
    checkStraightLine program 48 middle = true ∧ decodeAt program 56 = some negJump ∧
    checkStraightLine program 60 finish = true := by decide +kernel

theorem admitted_instructions :
    start.all localInstruction = true ∧ middle.all localInstruction = true ∧
    finish.all localInstruction = true := by decide +kernel

def first (s : State) := runDecoded [mulJump] (runDecoded start s)
def second (s : State) := runDecoded [negJump] (runDecoded middle s)
def finalState (s : State) := runDecoded finish s
end Crypto.BlsG2MulNegX.ARM64
