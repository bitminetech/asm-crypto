import Proofs.Ed25519ScalarReduce.ARMCode

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)

structure ArgumentView (s out : Arm64.State) (a b c d : BitVec 64) : Prop where
  first : out.readReg64 .x0 = a
  second : out.readReg64 .x1 = b
  third : out.readReg64 .x2 = c
  fourth : out.readReg64 .x3 = d
  resultPointer : out.readReg64 .x19 = s.readReg64 .x19
  modulusPointer : out.readReg64 .x20 = s.readReg64 .x20
  stack : out.sp = s.sp
  pc : out.pc = s.pc + 16
  memory : out.mem = s.mem
  status : out.status = s.status

theorem mulLower_arguments (s : Arm64.State) :
    ArgumentView s (runDecoded mulLowerArgs s) s.sp (s.readReg64 .x20 + 72)
      (s.readReg64 .x20) (s.sp + 64) := by
  constructor <;>
    simp (config := {decide := true}) [mulLowerArgs, runDecoded, Crypto.Poly1305.ARM64.addImm,
      Crypto.BlsFp12Conjugate.ARM64.move, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

theorem mulUpper_arguments (s : Arm64.State) :
    ArgumentView s (runDecoded mulUpperArgs s) (s.sp + 32) (s.readReg64 .x20 + 104)
      (s.readReg64 .x20) (s.sp + 96) := by
  constructor <;>
    simp (config := {decide := true}) [mulUpperArgs, runDecoded, Crypto.Poly1305.ARM64.addImm,
      Crypto.BlsFp12Conjugate.ARM64.move, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

theorem add_arguments (s : Arm64.State) :
    ArgumentView s (runDecoded addArgs s) s.sp (s.sp + 64) (s.sp + 96) (s.readReg64 .x20) := by
  constructor <;>
    simp (config := {decide := true}) [addArgs, runDecoded, Crypto.Poly1305.ARM64.addImm,
      Crypto.BlsFp12Conjugate.ARM64.move, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

end Crypto.Ed25519.ScalarReduce.ARM64
