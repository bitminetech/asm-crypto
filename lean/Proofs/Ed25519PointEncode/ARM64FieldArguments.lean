import Proofs.Ed25519PointEncode.ARM64PowerReplay

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch linkedBranch_effect linkedBranch_replays)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine decodeAt fragment_replay checkStraightLine_permitted)

inductive FieldStage where
  | multiplyX | multiplyY | freezeX | freezeY

def FieldStage.args : FieldStage → List Instr
  | .multiplyX => mulXArgs
  | .multiplyY => mulYArgs
  | .freezeX => freezeXArgs
  | .freezeY => freezeYArgs

def FieldStage.site : FieldStage → Nat
  | .multiplyX => 68
  | .multiplyY => 84
  | .freezeX => 96
  | .freezeY => 108

def FieldStage.target : FieldStage → Nat
  | .multiplyX | .multiplyY => multiplyOffset
  | .freezeX | .freezeY => freezeOffset

def FieldStage.start (stage : FieldStage) : Nat := stage.site - 4 * stage.args.length

def FieldStage.displacement (stage : FieldStage) : Word :=
  BitVec.ofNat 64 stage.target - BitVec.ofNat 64 stage.site

def FieldStage.enter (stage : FieldStage) (s : State) :=
  linkedBranch (runDecoded stage.args s) stage.displacement

def FieldStage.operand1 (stage : FieldStage) (s : State) : Word :=
  match stage with
  | .multiplyX => s.readReg64 .x20
  | .multiplyY => s.readReg64 .x20 + 32#64
  | .freezeX => s.sp + 32#64
  | .freezeY => s.sp + 64#64

def FieldStage.operand2 (stage : FieldStage) (s : State) : Word :=
  match stage with
  | .multiplyX | .multiplyY | .freezeX => s.sp
  | .freezeY => s.sp + 32#64

theorem FieldStage.decoded (stage : FieldStage) :
    checkStraightLine image stage.start stage.args = true ∧
    decodeAt image stage.site = some (.bl stage.displacement) := by
  cases stage <;> decide +kernel

theorem FieldStage.arguments (stage : FieldStage) (s : State) :
    let t := stage.enter s
    t.readReg64 .x0 = stage.operand1 s ∧ t.readReg64 .x1 = stage.operand2 s ∧
      t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
      t.sp = s.sp ∧ t.status = s.status ∧ t.mem = s.mem ∧
      t.pc = s.pc + BitVec.ofNat 64 (stage.target - stage.start) ∧
      t.readReg64 .lr = s.pc + BitVec.ofNat 64 (stage.site + 4 - stage.start) := by
  cases stage <;>
    simp (config := {decide := true}) [FieldStage.enter, FieldStage.args, FieldStage.start, FieldStage.site,
      FieldStage.target, FieldStage.displacement, FieldStage.operand1, FieldStage.operand2, mulXArgs,
      mulYArgs, freezeXArgs, freezeYArgs, fromSP, fromPoint, move, linkedBranch, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.evalAddSub, addWithCarry64_add, State.readReg64, State.readReg,
      State.writeReg64, State.writeReg, State.advancePC, State.setPC,
      RegFile.read, RegFile.write, BitVec.add_assoc, multiplyOffset, freezeOffset]

theorem multiplyX_destination (s : State) :
    (FieldStage.multiplyX.enter s).readReg64 .x2 = s.sp + 32#64 := by
  simp (config := {decide := true}) [FieldStage.enter, FieldStage.args, FieldStage.displacement, mulXArgs,
    fromSP, move, linkedBranch, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddSub, addWithCarry64_add,
    State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.advancePC, State.setPC,
    RegFile.read, RegFile.write]

theorem multiplyY_destination (s : State) :
    (FieldStage.multiplyY.enter s).readReg64 .x2 = s.sp + 64#64 := by
  simp (config := {decide := true}) [FieldStage.enter, FieldStage.args, FieldStage.displacement, mulYArgs,
    fromSP, fromPoint, linkedBranch, runDecoded, Arm64.execInstWithSvc, Arm64.evalAddSub,
    addWithCarry64_add, State.readReg64, State.readReg, State.writeReg64, State.writeReg,
    State.advancePC, State.setPC, RegFile.read, RegFile.write]

end Crypto.Ed25519.PointEncode.ARM64
