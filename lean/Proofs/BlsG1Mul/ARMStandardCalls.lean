import Proofs.BlsG1Mul.ARMStandardReturn

set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.BlsG1MulStandardImage
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt call_state)
open Crypto.ChaCha20.ARM64 (execute)

def program := Crypto.Poly1305.ARM64.routineImage arm64Instructions

inductive Child where | double | add | finish deriving DecidableEq

def Child.args : Child → List Instr
  | .double => [.addSubImm .W64 .ADD .x0 .sp 0 false, .addSubImm .W64 .ADD .x1 .sp 288 false]
  | .add => [.addSubImm .W64 .ADD .x0 .sp 288 false, .addSubImm .W64 .ADD .x1 .sp 144 false,
      .addSubImm .W64 .ADD .x2 .sp 0 false]
  | .finish => [.addSubImm .W64 .ADD .x0 .sp 0 false, .addSubImm .W64 .ADD .x1 .sp 144 false,
      .addSubImm .W64 .ADD .x2 .x19 0 false]

def Child.argumentOffset : Child → Nat | .double => 136 | .add => 292 | .finish => 404

def Child.callOffset : Child → Nat | .double => 144 | .add => 304 | .finish => 416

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
  first : t.readReg64 .x0 = s.sp + (if c = .add then 288#64 else 0#64)
  second : t.readReg64 .x1 = s.sp + (if c = .double then 288#64 else 144#64)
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
end Crypto.BlsG1Mul.ARM64.Standard
