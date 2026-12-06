import Proofs.Ed25519ScalarReduce.ARMArguments
import Proofs.ModularAdd.ARMMemory

namespace Crypto.Ed25519.ScalarReduce.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (writeLimbs)

def oneWords : Words := ⟨1, 0, 0, 0⟩

structure FinalArgumentView (s out : Arm64.State) : Prop where
  first : out.readReg64 .x0 = s.sp
  second : out.readReg64 .x1 = s.sp + 32
  third : out.readReg64 .x2 = s.readReg64 .x20
  fourth : out.readReg64 .x3 = s.readReg64 .x19
  stack : out.sp = s.sp
  pc : out.pc = s.pc + 36
  memory : out.mem = writeLimbs s.mem (s.sp + 32) oneWords
  status : out.status = s.status

set_option maxHeartbeats 4000000 in
theorem final_arguments (s : Arm64.State)
    (w0 : s.mem.canWrite (s.sp + 32#64) 8 = true)
    (w1 : s.mem.canWrite (s.sp + 40#64) 8 = true)
    (w2 : s.mem.canWrite (s.sp + 48#64) 8 = true)
    (w3 : s.mem.canWrite (s.sp + 56#64) 8 = true) :
    FinalArgumentView s (runDecoded finalArgs s) := by
  constructor <;>
    simp (config := {decide := true}) [finalArgs, runDecoded, Crypto.Poly1305.ARM64.addImm,
      Crypto.BlsFp12Conjugate.ARM64.move, Arm64.execInstWithSvc, Arm64.evalAddSub, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg64, Arm64.State.readReg,
      Arm64.State.writeReg64, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, addWithCarry64_add, Arm64.execStp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.setMem, Arm64.Memory.writeSized,
      writeLimbs, oneWords, Crypto.HMACSHA256.ARM64.writeWords, Crypto.P256.ModAdd.ARM64.wordAt,
      BitVec.add_assoc, w0, w1, w2, w3]

end Crypto.Ed25519.ScalarReduce.ARM64
