import Proofs.P256PointLoad.ARMCheck
import Proofs.ModularAdd.ARMMemory

namespace Crypto.P256.PointLoad.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add canWrite_write64)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

set_option maxRecDepth 14500
set_option maxHeartbeats 6900000

def storeCoordinate (offset : BitVec 12) : List Instr :=
  [.addSubImm .W64 .ADD .x15 .sp offset false,
   .stp .W64 .x9 .x10 (.Offset .x15 0), .stp .W64 .x11 .x12 (.Offset .x15 16)]

theorem store_x_image : checkStraightLine codeImage 116 (storeCoordinate 0) = true := by decide +kernel

theorem store_y_image : checkStraightLine codeImage 188 (storeCoordinate 32) = true := by decide +kernel

def storage (s : State) (offset : BitVec 12) : BitVec 64 := s.sp + offset.zeroExtend 64

def slotsWritable (s : State) (offset : BitVec 12) : Prop :=
  s.mem.canWrite (storage s offset) 8 = true ∧ s.mem.canWrite (storage s offset + 8#64) 8 = true ∧
    s.mem.canWrite (storage s offset + 16#64) 8 = true ∧ s.mem.canWrite (storage s offset + 24#64) 8 = true

structure StoredCoordinate (offset : BitVec 12) (s t : State) : Prop where
  memory : t.mem = writeLimbs s.mem (storage s offset) (limbs s)
  stack : t.sp = s.sp
  running : t.status = s.status
  pc : t.pc = s.pc + 12#64
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  pool : t.readReg64 .x28 = s.readReg64 .x28
  code : t.readReg64 .x0 = s.readReg64 .x0

theorem store_effect (s : State) (offset : BitVec 12) (writable : slotsWritable s offset) :
    StoredCoordinate offset s (runDecoded (storeCoordinate offset) s) := by
  obtain ⟨first, second, third, fourth⟩ := writable
  simp only [storage, BitVec.zeroExtend_eq_setWidth, BitVec.add_assoc] at first second third fourth
  constructor <;> simp (config := {decide := true}) [storeCoordinate, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, execStp, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.writeSized, State.readReg, State.writeReg, State.readReg64,
    State.writeReg64, State.advancePC, State.setMem, RegFile.read, RegFile.write, Reg.x15, Reg.x9, Reg.x10, Reg.x11,
    Reg.x12, Reg.x19, Reg.x20, Reg.x28, Reg.x0, storage, limbs, writeLimbs, wordAt, writeWords,
    BitVec.add_assoc, canWrite_write64, first, second, third, fourth]

def copyOne : List Instr :=
  [.addSubImm .W64 .ADD .x13 .x28 40 false, .addSubImm .W64 .ADD .x14 .x19 64 false,
   .ldp .W64 false .x9 .x10 (.Offset .x13 0), .ldp .W64 false .x11 .x12 (.Offset .x13 16),
   .stp .W64 .x9 .x10 (.Offset .x14 0), .stp .W64 .x11 .x12 (.Offset .x14 16)]

theorem copy_one_image : checkStraightLine codeImage 240 copyOne = true := by decide +kernel

structure CopiedOne (s t : State) : Prop where
  memory : t.mem = writeLimbs s.mem (s.readReg64 .x19 + 64#64) (readLimbs s.mem (s.readReg64 .x28 + 40#64))
  pc : t.pc = s.pc + 24#64
  input : t.readReg64 .x20 = s.readReg64 .x20
  output : t.readReg64 .x19 = s.readReg64 .x19
  pool : t.readReg64 .x28 = s.readReg64 .x28
  stack : t.sp = s.sp
  running : t.status = s.status

theorem copy_one_effect (s : State) (source : ReadBlock s.mem (s.readReg64 .x28 + 40#64))
    (target : WriteBlock s.mem (s.readReg64 .x19 + 64#64)) : CopiedOne s (runDecoded copyOne s) := by
  obtain ⟨a, b, c, d⟩ := source
  obtain ⟨e, f, g, h⟩ := target
  simp (config := {decide := true}) [State.readReg64, RegFile.read, Reg.x19, Reg.x28,
    BitVec.add_assoc] at a b c d e f g h
  constructor <;> simp (config := {decide := true}) [copyOne, runDecoded, execInstWithSvc,
    execAddSubImm, evalAddSub, addWithCarry64_add, execLdp, execStp, checkAddrSPAligned, checkRegSPAligned,
    AddrMode.baseReg, evalAddrMode, Memory.readSized, Memory.writeSized, State.readReg, State.writeReg,
    State.readReg64, State.writeReg64, State.advancePC, State.setMem, RegFile.read, RegFile.write,
    Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x19, Reg.x20, Reg.x28,
    readLimbs, writeLimbs, wordAt, writeWords, BitVec.add_assoc, canWrite_write64, a, b, c, d, e, f, g, h]

end Crypto.P256.PointLoad.ARM64
