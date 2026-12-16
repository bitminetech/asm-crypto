import Proofs.BlsG2Mul.ARMCode

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Mul.ARM64
open Arm64
open Crypto.BlsG2MulProfileImage
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt call_state)
open Crypto.ChaCha20.ARM64 (execute)

def program := Crypto.Poly1305.ARM64.routineImage arm64Instructions

inductive Child where | double | add | finish deriving DecidableEq

def Child.args : Child → List Instr
  | .double => [.addSubImm .W64 .ADD .x0 .sp 0 false, .addSubImm .W64 .ADD .x1 .x19 0 false]
  | .add => [.addSubImm .W64 .ADD .x0 .x19 0 false, .addSubImm .W64 .ADD .x1 .sp 288 false,
      .addSubImm .W64 .ADD .x2 .sp 0 false]
  | .finish => [.addSubImm .W64 .ADD .x0 .sp 0 false, .addSubImm .W64 .ADD .x1 .sp 288 false,
      .addSubImm .W64 .ADD .x2 .x19 0 false]

def Child.argumentOffset : Child → Nat | .double => 176 | .add => 372 | .finish => 524

def Child.callOffset : Child → Nat | .double => 184 | .add => 384 | .finish => 536

def Child.target : Child → Int | .double => arm64DoubleDelta | .add | .finish => arm64AddDelta

def Child.jump (c : Child) : Instr := .bl (BitVec.ofInt 64 (c.target - (Int.ofNat c.callOffset)))

theorem Child.checked (c : Child) :
    checkStraightLine program c.argumentOffset c.args = true ∧
    decodeAt program c.callOffset = some c.jump := by cases c <;> decide +kernel

def Child.entered (c : Child) (s : State) := runDecoded [c.jump] (runDecoded c.args s)
def Child.events (c : Child) (s : State) : List InstructionObservation :=
  decodedEvents c.args s ++ [instructionObservation c.jump (runDecoded c.args s)]

structure Prepared (c : Child) (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + BitVec.ofInt 64 c.target
  link : t.readReg64 .lr = base + BitVec.ofNat 64 (c.callOffset + 4)
  first : t.readReg64 .x0 = (if c = .add then s.readReg64 .x19 else s.sp)
  second : t.readReg64 .x1 = (if c = .double then s.readReg64 .x19 else s.sp + 288#64)
  result : c ≠ .double → t.readReg64 .x2 = (if c = .finish then s.readReg64 .x19 else s.sp)
  stack : t.sp = s.sp
  live : t.status = s.status
  memory : t.mem = s.mem

theorem Child.prepared (c : Child) {base : BitVec 64} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 c.argumentOffset) : Prepared c base s (c.entered s) := by
  cases c <;> constructor <;>
    simp (config := {decide := true}) [Child.entered, Child.args, Child.jump, Child.target,
      Child.callOffset, Child.argumentOffset, arm64DoubleDelta, arm64AddDelta, runDecoded,
      execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, State.advancePC, State.setPC, RegFile.read, RegFile.write,
      pc, BitVec.add_assoc, addWithCarry64_add]


#print axioms Child.checked
#print axioms Child.prepared
end Crypto.BlsG2Mul.ARM64
