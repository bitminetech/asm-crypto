import Proofs.Ed25519Sign.Stage
import Proofs.Ed25519Sign.ARM64Image
import Proofs.Poly1305.ARM64CallerFrame
import Proofs.Ed25519PublicKey.ARM64LinkedBranch

namespace Crypto.Ed25519.Sign.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave routineImage checkStraightLine decodeAt)

def program := routineImage image

def save := callerEnter 480#12

def restore := callerLeave 480#12

def add (destination source : Reg) (offset : BitVec 12) : Instr :=
  .addSubImm .W64 .ADD destination source offset false

def copy (destination source : Reg) : Instr :=
  .logicalShift .W64 .ORR destination .xzr source .LSL 0

def stageStart : Stage → Nat
  | .expand => 32
  | .publicMultiply => 56
  | .publicEncode => 72
  | .nonceHash => 84
  | .nonceReduce => 104
  | .nonceMultiply => 116
  | .nonceEncode => 132
  | .challengeHash => 144
  | .challengeReduce => 164
  | .challengeMultiply => 176
  | .unscale => 196
  | .scalarAdd => 216

def stageTarget : Stage → Nat
  | .expand => 720
  | .publicMultiply | .nonceMultiply => 2272
  | .publicEncode | .nonceEncode => 3680
  | .nonceHash | .challengeHash => 880
  | .nonceReduce | .challengeReduce => 1040
  | .challengeMultiply | .unscale => 1280
  | .scalarAdd => 2176

def stageSetup : Stage → List Instr
  | .expand => [copy .x19 .x1, copy .x20 .x2, .adr false .x21 5872, .nop, add .x1 .sp 0]
  | .publicMultiply => [add .x0 .sp 0, .adr false .x1 5988, add .x2 .sp 352]
  | .publicEncode => [add .x1 .sp 96, add .x0 .sp 352]
  | .nonceHash => [add .x0 .sp 32, .adr false .x1 920, copy .x2 .x19, add .x3 .sp 128]
  | .nonceReduce => [add .x1 .sp 256, add .x0 .sp 128]
  | .nonceMultiply => [add .x0 .sp 256, .adr false .x1 5928, add .x2 .sp 352]
  | .nonceEncode => [add .x1 .sp 64, add .x0 .sp 352]
  | .challengeHash => [add .x0 .sp 64, .adr false .x1 868, copy .x2 .x19, add .x3 .sp 192]
  | .challengeReduce => [add .x1 .sp 288, add .x0 .sp 192]
  | .challengeMultiply => [add .x0 .sp 0, add .x1 .sp 288, copy .x2 .x21, add .x3 .sp 320]
  | .unscale => [add .x0 .sp 320, add .x1 .x21 72, copy .x2 .x21, add .x3 .sp 128]
  | .scalarAdd => [add .x0 .sp 256, add .x1 .sp 128, copy .x2 .x21, add .x3 .x20 32]

def stageSite (stage : Stage) : Nat := (stageStart stage) + 4 * (stageSetup stage).length

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem stage_decodes (stage : Stage) :
    (List.range (stageSetup stage).length).mapM (fun i => decodeAt program ((stageStart stage) + 4 * i)) = some (stageSetup stage) ∧
    decodeAt program (stageSite stage) =
      some (.bl (BitVec.ofNat 64 (stageTarget stage) - BitVec.ofNat 64 (stageSite stage))) := by
  cases stage <;> decide +kernel

theorem frame_decodes :
    checkStraightLine program 0 save = true ∧ checkStraightLine program 268 restore = true := by
  decide +kernel

def ReadArgs (s : State) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  (s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2, s.readReg64 .x3)

def stageArguments (stage : Stage) (s : State) : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let message := s.readReg64 .x19
  let signature := s.readReg64 .x20
  let modulus := s.readReg64 .x21
  let sp := s.sp
  match stage with
  | .expand => (s.readReg64 .x0, sp, s.readReg64 .x2, s.readReg64 .x3)
  | .publicMultiply => (sp, s.pc + 5992, sp + 352, s.readReg64 .x3)
  | .publicEncode => (sp + 352, sp + 96, s.readReg64 .x2, s.readReg64 .x3)
  | .nonceHash => (sp + 32, s.pc + 924, message, sp + 128)
  | .nonceReduce => (sp + 128, sp + 256, s.readReg64 .x2, s.readReg64 .x3)
  | .nonceMultiply => (sp + 256, s.pc + 5932, sp + 352, s.readReg64 .x3)
  | .nonceEncode => (sp + 352, sp + 64, s.readReg64 .x2, s.readReg64 .x3)
  | .challengeHash => (sp + 64, s.pc + 872, message, sp + 192)
  | .challengeReduce => (sp + 192, sp + 288, s.readReg64 .x2, s.readReg64 .x3)
  | .challengeMultiply => (sp, sp + 288, modulus, sp + 320)
  | .unscale => (sp + 320, modulus + 72, modulus, sp + 128)
  | .scalarAdd => (sp + 256, sp + 128, modulus, signature + 32)

set_option maxHeartbeats 2500000 in
theorem stage_arguments (stage : Stage) (s : State) :
    let t := runDecoded (stageSetup stage) s
    ReadArgs t = (stageArguments stage) s ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
    t.pc = s.pc + BitVec.ofNat 64 (4 * (stageSetup stage).length) := by
  cases stage <;>
    simp (config := {decide := true}) [stageSetup, stageArguments, ReadArgs, copy, add, runDecoded,
      execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, evalAddSub,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg,
      State.advancePC, RegFile.read, RegFile.write, addWithCarry64_add, BitVec.add_assoc]

theorem stage_saved_arguments (stage : Stage) (s : State) :
    let t := runDecoded (stageSetup stage) s
    (t.readReg64 .x19, t.readReg64 .x20, t.readReg64 .x21) =
      match stage with
      | .expand => (s.readReg64 .x1, s.readReg64 .x2, s.pc + 5880)
      | _ => (s.readReg64 .x19, s.readReg64 .x20, s.readReg64 .x21) := by
  cases stage <;>
    simp (config := {decide := true}) [stageSetup, copy, add, runDecoded,
      execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64, evalAddSub,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg,
      State.advancePC, RegFile.read, RegFile.write, addWithCarry64_add, BitVec.add_assoc]

#print axioms stage_decodes
#print axioms frame_decodes
#print axioms stage_arguments
#print axioms stage_saved_arguments

end Crypto.Ed25519.Sign.ARM64
