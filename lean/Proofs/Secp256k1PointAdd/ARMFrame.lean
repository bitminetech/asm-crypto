import Proofs.Secp256k1PointAdd.ARMArguments
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.Secp256k1.PointAdd.ARM64

open Arm64 (Instr Reg State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave checkStraightLine reserveLocals enter_caller
  run_append)
open Crypto.HMACSHA256.ARM64 (enteredState)
open PointAddImage.ARM64 (instructions)

set_option maxRecDepth 20000
set_option maxHeartbeats 8500000

def setup : List Instr :=
  [move .x19 .x2, .adr false .x28 0xbbc#64, .adr false .x27 0xcc8#64]

def copyCoordinate (dst src : Reg) (target source : BitVec 12) : List Instr :=
  [.addSubImm .W64 .ADD .x13 src source false, .addSubImm .W64 .ADD .x14 dst target false,
    .ldp .W64 false .x9 .x10 (.Offset .x13 0),
    .ldp .W64 false .x11 .x12 (.Offset .x13 16),
    .stp .W64 .x9 .x10 (.Offset .x14 0),
    .stp .W64 .x11 .x12 (.Offset .x14 16)]

def copyInput : List Instr :=
  copyCoordinate .sp .x0 0 0 ++ copyCoordinate .sp .x0 32 32 ++ copyCoordinate .sp .x0 64 64 ++
  copyCoordinate .sp .x1 96 0 ++ copyCoordinate .sp .x1 128 32 ++ copyCoordinate .sp .x1 160 64

def copyResult : List Instr :=
  copyCoordinate .x19 .sp 0 192 ++ copyCoordinate .x19 .sp 32 224 ++ copyCoordinate .x19 .sp 64 256

theorem frame_checked :
    checkStraightLine codeImage 0 (callerEnter 448 ++ setup ++ copyInput) = true ∧
    checkStraightLine codeImage 848 (copyResult ++ callerLeave 448) = true := by
  decide +kernel

structure SetUp (s t : State) : Prop where
  resultAddress : t.readReg64 .x19 = s.readReg64 .x2
  inputAddress : t.readReg64 .x0 = s.readReg64 .x0
  secondAddress : t.readReg64 .x1 = s.readReg64 .x1
  modulusAddress : t.readReg64 .x28 = s.pc + 0xbc0#64
  coefficientAddress : t.readReg64 .x27 = s.pc + 0xcd0#64
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  status : t.status = s.status
  pc : t.pc = s.pc + 12#64

theorem setup_effect (s : State) : SetUp s (runDecoded setup s) := by
  constructor <;> simp (config := {decide := true}) [setup, move, runDecoded, Arm64.execInstWithSvc,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.Reg.x2, Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x19, Arm64.Reg.x27, Arm64.Reg.x28,
    Arm64.Reg.xzr, BitVec.add_assoc]

end Crypto.Secp256k1.PointAdd.ARM64
