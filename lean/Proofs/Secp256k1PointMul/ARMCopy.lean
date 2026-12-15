import Proofs.Secp256k1PointMul.ARMFragments
import Proofs.ModularAdd.ARMMemory
import Proofs.ARM64.ImportedZeroPad

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (Instr Reg State)
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Secp256k1.PointDouble.ARM64 (copyCoordinate)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

inductive CopyDirection where
  | input
  | montgomeryOne
  | output

def copyAt (direction : CopyDirection) (target source : BitVec 12) : List Instr :=
  match direction with
  | .input => copyCoordinate .sp .x0 target source
  | .montgomeryOne => copyCoordinate .sp .x28 target source
  | .output => copyCoordinate .x19 .sp target source

def sourceAt (s : State) (direction : CopyDirection) (offset : BitVec 12) : BitVec 64 :=
  (match direction with | .input => s.readReg64 .x0 | .montgomeryOne => s.readReg64 .x28 | .output => s.sp) + offset.zeroExtend 64

def targetAt (s : State) (direction : CopyDirection) (offset : BitVec 12) : BitVec 64 :=
  (match direction with | .input | .montgomeryOne => s.sp | .output => s.readReg64 .x19) + offset.zeroExtend 64

structure Copied (direction : CopyDirection) (target source : BitVec 12) (s t : State) : Prop where
  memory : t.mem = writeLimbs s.mem (targetAt s direction target) (readLimbs s.mem (sourceAt s direction source))
  pc : t.pc = s.pc + 24#64
  sourceAddress : t.readReg64 .x0 = s.readReg64 .x0
  scalarAddress : t.readReg64 .x20 = s.readReg64 .x20
  index : t.readReg64 .x21 = s.readReg64 .x21
  outputAddress : t.readReg64 .x19 = s.readReg64 .x19
  modulusAddress : t.readReg64 .x28 = s.readReg64 .x28
  stack : t.sp = s.sp
  live : t.status = s.status

theorem copied (s : State) (direction : CopyDirection) (target source : BitVec 12)
    (readable : ReadBlock s.mem (sourceAt s direction source))
    (writable : WriteBlock s.mem (targetAt s direction target)) :
    Copied direction target source s (runDecoded (copyAt direction target source) s) := by
  obtain ⟨a, b, c, d⟩ := readable
  obtain ⟨e, f, g, h⟩ := writable
  cases direction <;>
    simp (config := {decide := true}) [sourceAt, targetAt, Arm64.State.readReg64,
      Arm64.RegFile.read, Arm64.Reg.x0, Arm64.Reg.x28, Arm64.Reg.x19, BitVec.add_assoc] at a b c d e f g h
  all_goals
    constructor <;> simp (config := {decide := true}) [copyAt, copyCoordinate, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.execLdp, Arm64.execStp,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setMem,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
      Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x21, Arm64.Reg.x28,
      sourceAt, targetAt, readLimbs, writeLimbs, wordAt, writeWords, BitVec.add_assoc,
      canWrite_write64, a, b, c, d, e, f, g, h]

end Crypto.Secp256k1.PointMul.ARM64
