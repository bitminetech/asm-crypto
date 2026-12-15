import Proofs.Secp256k1PublicKey.ARMRejected
import Proofs.Secp256k1PublicKey.ARMCalls
import Proofs.Secp256k1PointMul.ARMCopy

namespace Crypto.Secp256k1.PublicKey.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64)
open Crypto.Secp256k1.PointDouble.ARM64 (copyCoordinate)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 25000
set_option maxHeartbeats 3500000

def storeScalar : List Instr :=
  [.addSubImm .W64 .ADD .x15 .sp 0 false,
   .stp .W64 .x9 .x10 (.Offset .x15 0), .stp .W64 .x11 .x12 (.Offset .x15 16)]

def locate (delta : BitVec 64) : List Instr := [.adr false .x17 delta]

def tableCopy (dest source : BitVec 12) : List Instr := copyCoordinate .sp .x17 dest source

def setupMul : List Instr := storeScalar ++ locate 0x1ba0#64 ++ tableCopy 32 0 ++ tableCopy 64 32 ++
  locate 0x1a9c#64 ++ tableCopy 96 40

theorem setup_bytes : span 29 23 = setupMul := by decide +kernel

structure ScalarStored (s t : State) : Prop where
  memory : t.mem = writeLimbs s.mem s.sp (limbs s)
  pc : t.pc = s.pc + 12#64
  sp : t.sp = s.sp
  output : t.readReg64 .x20 = s.readReg64 .x20
  live : t.status = s.status

set_option linter.unusedSimpArgs false in
theorem scalar_stored (s : State) (writable : WriteBlock s.mem s.sp) : ScalarStored s (runDecoded storeScalar s) := by
  obtain ⟨a, b, c, d⟩ := writable
  constructor <;> simp (config := {decide := true}) [storeScalar, limbs, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, execStp, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.writeSized, State.readReg, State.writeReg, State.readReg64,
    State.writeReg64, State.advancePC, State.setMem, RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11,
    Reg.x12, Reg.x15, Reg.x20, canWrite_write64, writeLimbs, wordAt, writeWords, BitVec.add_assoc, a, b, c, d]

structure Located (delta : BitVec 64) (s t : State) : Prop where
  address : t.readReg64 .x17 = s.pc + delta
  memory : t.mem = s.mem
  sp : t.sp = s.sp
  pc : t.pc = s.pc + 4#64
  output : t.readReg64 .x20 = s.readReg64 .x20
  live : t.status = s.status

set_option linter.unusedSimpArgs false in
theorem located (s : State) (delta : BitVec 64) : Located delta s (runDecoded (locate delta) s) := by
  constructor <;> simp (config := {decide := true}) [locate, runDecoded, execInstWithSvc, State.readReg64,
    State.writeReg64, State.readReg, State.writeReg, State.advancePC, RegFile.read, RegFile.write, Reg.x17, Reg.x20]

structure Copied (dst src : BitVec 12) (s t : State) : Prop where
  memory : t.mem = writeLimbs s.mem (s.sp + dst.zeroExtend 64)
    (readLimbs s.mem (s.readReg64 .x17 + src.zeroExtend 64))
  pc : t.pc = s.pc + 24#64
  table : t.readReg64 .x17 = s.readReg64 .x17
  output : t.readReg64 .x20 = s.readReg64 .x20
  sp : t.sp = s.sp
  live : t.status = s.status

set_option linter.unusedSimpArgs false in
theorem copied (s : State) (dst src : BitVec 12)
    (readable : ReadBlock s.mem (s.readReg64 .x17 + src.zeroExtend 64))
    (writable : WriteBlock s.mem (s.sp + dst.zeroExtend 64)) :
    Copied dst src s (runDecoded (tableCopy dst src) s) := by
  obtain ⟨a, b, c, d⟩ := readable
  obtain ⟨e, f, g, h⟩ := writable
  simp (config := {decide := true}) [State.readReg64, RegFile.read, Reg.x17, BitVec.add_assoc] at a b c d e f g h
  constructor <;>
    simp (config := {decide := true}) [tableCopy, copyCoordinate, runDecoded, execInstWithSvc, execAddSubImm,
      evalAddSub, addWithCarry64_add, execLdp, execStp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
      evalAddrMode, Memory.readSized, Memory.writeSized, State.readReg, State.writeReg, State.readReg64,
      State.writeReg64, State.advancePC, State.setMem, RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12,
      Reg.x13, Reg.x14, Reg.x17, Reg.x20, readLimbs, writeLimbs, wordAt, writeWords, BitVec.add_assoc,
      canWrite_write64, a, b, c, d, e, f, g, h]

end Crypto.Secp256k1.PublicKey.ARM64
