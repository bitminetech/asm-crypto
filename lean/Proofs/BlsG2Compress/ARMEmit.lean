import Proofs.BlsG2Compress.ARMEntry
import Proofs.ARM64.ImportedMemory
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (DataAccess InstructionObservation dataAccesses instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def resultByte (s : State) : BitVec 8 :=
  ((s.mem.read8 (s.readReg64 .x20)).zeroExtend 32 ||| 128#32 |||
    ((s.readReg64 .x21).setWidth 32 <<< 6) ||| ((s.mem.read64 (s.sp + 192#64)).setWidth 32 <<< 5)).setWidth 8

structure Emitted (s t : State) : Prop where
  memory : t.mem = s.mem.write8 (s.readReg64 .x20) (resultByte s)
  stack : t.sp = s.sp
  pc : t.pc = s.pc + 24#64
  live : t.status = s.status

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6500000 in
theorem emit_effect (s : State) (align : s.spAligned = true)
    (signRead : s.mem.canRead (s.sp + 192#64) 8 = true)
    (resultRead : s.mem.canRead (s.readReg64 .x20) 1 = true)
    (resultWrite : s.mem.canWrite (s.readReg64 .x20) 1 = true) :
    Emitted s (runDecoded emit s) := by
  simp only [State.spAligned] at align
  simp (config := {decide := true}) only [State.readReg64, State.readReg, Arm64.Reg.x20,
    Arm64.RegFile.read, BitVec.reduceBEq, if_false] at resultRead resultWrite
  constructor <;>
    simp (config := {decide := true}) [emit, runDecoded, resultByte, Arm64.execInstWithSvc, Arm64.execLdr,
      Arm64.execStr, Arm64.execLogicalShift, Arm64.execLogicalImm, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, State.spAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode,
      Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.evalLogical, Arm64.shiftVal,
      Arm64.shift32, Arm64.shift64, Arm64.MemWidth.bytes, State.setMem, State.readReg,
      State.readReg32, State.writeReg, State.readReg64, State.writeReg64,
      State.advancePC, State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x10,
      Arm64.Reg.x20, Arm64.Reg.x21, BitVec.add_assoc, align, signRead, resultRead, resultWrite]

private theorem flag_value (a : UInt8) (infinity sign : Bool) :
    (a.toBitVec.zeroExtend 32 ||| 128#32 |||
      ((BitVec.ofNat 64 infinity.toNat).setWidth 32 <<< 6) |||
      ((BitVec.ofNat 64 sign.toNat).setWidth 32 <<< 5)).setWidth 8 =
      (a ||| flags infinity sign).toBitVec := by
  cases infinity <;> cases sign <;> simp [flags, Bool.toNat, UInt8.toBitVec_or] <;> bv_kernel

theorem resultByte_agrees (s : State) (first : UInt8) (infinity sign : Bool)
    (before : s.mem.read8 (s.readReg64 .x20) = first.toBitVec)
    (zero : s.readReg64 .x21 = BitVec.ofNat 64 infinity.toNat)
    (readSign : s.mem.read64 (s.sp + 192#64) = BitVec.ofNat 64 sign.toNat) :
    resultByte s = (first ||| flags infinity sign).toBitVec := by
  unfold resultByte
  rw [before, zero, readSign]
  exact flag_value first infinity sign

def emitEvents (pc sp output : BitVec 64) : List InstructionObservation :=
  let observe := fun (offset : BitVec 64) (touches : List DataAccess) =>
    (⟨pc + offset, pc + offset + 4#64, sp, sp, touches⟩ : InstructionObservation)
  [observe 0 [⟨false, sp + 192#64, 8⟩], observe 4 [⟨false, output, 1⟩],
    observe 8 [], observe 12 [], observe 16 [], observe 20 [⟨true, output, 1⟩]]

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6700000 in
theorem emit_trace (s : State) (align : s.spAligned = true)
    (signRead : s.mem.canRead (s.sp + 192#64) 8 = true)
    (resultRead : s.mem.canRead (s.readReg64 .x20) 1 = true)
    (resultWrite : s.mem.canWrite (s.readReg64 .x20) 1 = true) :
    decodedEvents emit s = emitEvents s.pc s.sp (s.readReg64 .x20) := by
  simp only [State.spAligned] at align
  simp (config := {decide := true}) only [State.readReg64, Arm64.RegFile.read, if_false] at resultRead resultWrite
  simp (config := {decide := true}) [emit, emitEvents, decodedEvents, instructionObservation,
      dataAccesses, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execLogicalShift,
      Arm64.execLogicalImm, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, State.spAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.Memory.readSized, Arm64.Memory.writeSized,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift32, Arm64.shift64, Arm64.MemWidth.bytes,
      State.setMem, State.readReg, State.readReg32, State.writeReg, State.readReg64, State.writeReg64,
      State.advancePC, State.setPC, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x10,
      Arm64.Reg.x20, Arm64.Reg.x21, BitVec.add_assoc, align, signRead, resultRead, resultWrite]

end Crypto.BlsG2Compress.ARM64
