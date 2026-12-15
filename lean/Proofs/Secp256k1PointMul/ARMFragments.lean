import Proofs.Secp256k1PointMul.ARMLinked
import Proofs.Secp256k1PointMul.ARMSelect
import Proofs.Secp256k1PointDouble.ARMFrame

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (Instr State)

set_option maxRecDepth 14000
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave checkStraightLine fragment_replay
  checkStraightLine_permitted decodeAt call_state)
open Crypto.Secp256k1.PointDouble.ARM64 (copyCoordinate move)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def setup : List Instr :=
  [move .x19 .x2, move .x20 .x1, .adr false .x28 0xd28#64]

def copyBase : List Instr :=
  copyCoordinate .sp .x0 192 0 ++ copyCoordinate .sp .x0 224 32 ++ copyCoordinate .sp .x0 256 64

def seed : List Instr :=
  [.stp .W64 .xzr .xzr (.Offset .sp 0), .stp .W64 .xzr .xzr (.Offset .sp 16)] ++
  copyCoordinate .sp .x28 32 40 ++
  [.stp .W64 .xzr .xzr (.Offset .sp 64), .stp .W64 .xzr .xzr (.Offset .sp 80),
    .moveWide .W64 .MOVZ .x21 255 0]

def enter : List Instr := callerEnter 288 ++ setup ++ copyBase ++ seed

def copyResult : List Instr :=
  copyCoordinate .x19 .sp 0 0 ++ copyCoordinate .x19 .sp 32 32 ++ copyCoordinate .x19 .sp 64 64

def leave : List Instr := copyResult ++ callerLeave 288

inductive Child where
  | double
  | add

def Child.arguments : Child → List Instr
  | .double => [.addSubImm .W64 .ADD .x0 .sp 0 false, .addSubImm .W64 .ADD .x1 .sp 96 false]
  | .add => [.addSubImm .W64 .ADD .x0 .sp 96 false, .addSubImm .W64 .ADD .x1 .sp 192 false,
      .addSubImm .W64 .ADD .x2 .sp 0 false]

def Child.argumentOffset : Child → Nat
  | .double => 160
  | .add => 172

def Child.callOffset : Child → Nat
  | .double => PointMulImage.ARM64.doubleSite
  | .add => PointMulImage.ARM64.addSite

def Child.offset : Child → Nat
  | .double => PointMulImage.ARM64.doubleTarget
  | .add => PointMulImage.ARM64.addTarget

def Child.jump (c : Child) : Instr := .bl (BitVec.ofNat 64 (c.offset - c.callOffset))

theorem checked_frame :
    checkStraightLine mulImage 0 enter = true ∧ checkStraightLine mulImage 260 leave = true :=
  by decide +kernel

theorem Child.checked (c : Child) :
    checkStraightLine mulImage c.argumentOffset c.arguments = true ∧
      decodeAt mulImage c.callOffset = some c.jump := by cases c <;> decide +kernel

structure SetUp (s t : State) : Prop where
  resultAddress : t.readReg64 .x19 = s.readReg64 .x2
  scalarAddress : t.readReg64 .x20 = s.readReg64 .x1
  baseAddress : t.readReg64 .x0 = s.readReg64 .x0
  modulusAddress : t.readReg64 .x28 = s.pc + 0xd30#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  status : t.status = s.status
  pc : t.pc = s.pc + 12#64

theorem setup_effect (s : State) : SetUp s (runDecoded setup s) := by
  constructor <;> simp (config := {decide := true}) [setup, move, runDecoded, Arm64.execInstWithSvc,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.Reg.x2, Arm64.Reg.x1, Arm64.Reg.x0, Arm64.Reg.x19, Arm64.Reg.x20,
    Arm64.Reg.x28, Arm64.Reg.xzr, BitVec.add_assoc]

def Child.entered (c : Child) (s : State) : State :=
  runDecoded [c.jump] (runDecoded c.arguments s)

def Child.events (c : Child) (s : State) : List InstructionObservation :=
  decodedEvents c.arguments s ++ [instructionObservation c.jump (runDecoded c.arguments s)]

structure Prepared (c : Child) (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 c.offset
  link : t.readReg64 .lr = base + BitVec.ofNat 64 (c.callOffset + 4)
  output : t.readReg64 (match c with | .double => .x1 | .add => .x2) = s.sp + (match c with | .double => 96#64 | .add => 0#64)
  first : t.readReg64 .x0 = s.sp + (match c with | .double => 0#64 | .add => 96#64)
  second : c = .add → t.readReg64 .x1 = s.sp + 192#64
  stack : t.sp = s.sp
  live : t.status = s.status
  memory : t.mem = s.mem

set_option maxHeartbeats 3500000 in
theorem Child.prepared (c : Child) {base : BitVec 64} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 c.argumentOffset) : Prepared c base s (c.entered s) := by
  cases c <;> constructor <;>
    simp (config := {decide := true}) [Child.entered, Child.arguments, Child.jump, Child.offset,
      Child.callOffset, Child.argumentOffset, PointMulImage.ARM64.addSite, PointMulImage.ARM64.addTarget,
      PointMulImage.ARM64.doubleSite, PointMulImage.ARM64.doubleTarget, runDecoded,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
      Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x2, Arm64.Reg.lr, pc,
      BitVec.add_assoc, addWithCarry64_add]

end Crypto.Secp256k1.PointMul.ARM64
