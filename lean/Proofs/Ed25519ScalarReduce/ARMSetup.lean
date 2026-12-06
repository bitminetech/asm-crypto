import Proofs.Ed25519ScalarReduce.ARMFragments

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm callerEnter)
open Crypto.HMACSHA256.ARM64 (saveCode)

def capturePointers : List Arm64.Instr :=
  [move .x19 .x1, .adr false .x20 (armModulusDelta - 36), addImm .x15 .sp 0]

theorem setup_shape :
    setup = callerEnter 128 ++ capturePointers ++ copyBlock 0 ++ copyBlock 32 := by
  decide +kernel

structure CapturedPointers (base : BitVec 64) (s out : Arm64.State) : Prop where
  input : out.readReg64 .x0 = s.readReg64 .x0
  output : out.readReg64 .x19 = s.readReg64 .x1
  modulus : out.readReg64 .x20 = base + armModulusDelta
  locals : out.readReg64 .x15 = s.sp
  stack : out.sp = s.sp
  pc : out.pc = base + 44
  memory : out.mem = s.mem
  status : out.status = s.status

theorem capture_effect (base : BitVec 64) (s : Arm64.State) (cursor : s.pc = base + 32) :
    CapturedPointers base s (runDecoded capturePointers s) := by
  constructor <;>
    simp (config := {decide := true}) [capturePointers, runDecoded, move, addImm, armModulusDelta,
      Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal,
      Arm64.shift64, Arm64.State.readReg64, Arm64.State.readReg, Arm64.State.writeReg64,
      Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      addWithCarry64_add, BitVec.add_assoc, cursor]

end Crypto.Ed25519.ScalarReduce.ARM64
