import Proofs.AES128GCMAE.ARMFragments
import Proofs.ARM64.ImportedFetchMemory
import Proofs.Poly1305.ARM64AeadTraceFragments

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation dataAccesses addWithCarry64_add canWrite_writeSized)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (stepEvents nextEvent traceReads traceWrites)

def tagAddress (s : State) : BitVec 64 := s.readReg64 .x25 + s.readReg64 .x24

def wroteTag (s : State) : Memory :=
  let first := s.mem.read64 (s.sp + 768#64) ^^^ s.mem.read64 (s.sp + 720#64)
  let second := s.mem.read64 (s.sp + 776#64) ^^^ s.mem.read64 (s.sp + 728#64)
  (s.mem.write64 (tagAddress s) first).write64 (tagAddress s + 8#64) second

def wroteHeader (s : State) : Memory :=
  ((wroteTag s).write64 (s.readReg64 .x23 + 8#64) 24#64).write64
    (s.readReg64 .x23 + 16#64) (s.readReg64 .x24 + 16#64)

structure WritebackAccess (s : State) : Prop where
  hashFirst : s.mem.canRead (s.sp + 768#64) 8 = true
  hashSecond : s.mem.canRead (s.sp + 776#64) 8 = true
  maskFirst : s.mem.canRead (s.sp + 720#64) 8 = true
  maskSecond : s.mem.canRead (s.sp + 728#64) 8 = true
  tagFirst : s.mem.canWrite (tagAddress s) 8 = true
  tagSecond : s.mem.canWrite (tagAddress s + 8#64) 8 = true
  offset : s.mem.canWrite (s.readReg64 .x23 + 8#64) 8 = true
  count : s.mem.canWrite (s.readReg64 .x23 + 16#64) 8 = true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem writeback_effect (s : State) (grants : WritebackAccess s) :
    let out := runDecoded writeResult s
    out.mem = wroteHeader s ∧ out.readReg64 .x0 = 0#64 ∧ out.pc = s.pc + 52#64 ∧
      out.status = s.status ∧ out.sp = s.sp := by
  obtain ⟨ha, hb, ma, mb, ta, tb, offset, count⟩ := grants
  simp only [tagAddress, Reg.x23, Reg.x24, Reg.x25, BitVec.add_assoc] at ta tb offset count
  simp (config := {decide := true}) [writeResult, addOffset, addRegisters, wroteHeader, wroteTag, tagAddress, runDecoded,
    execInstWithSvc, execAddSubImm, execAddSubShift, execLdp, execStp, execMoveWide, execStr,
    evalAddSub, evalLogical, addWithCarry64_add, State.readReg, State.writeReg, shiftVal, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
    MemWidth.bytes, Reg.x0, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x23, Reg.x24, Reg.x25,
    ha, hb, ma, mb, ta, tb, offset, count, BitVec.add_assoc]
  rfl

def writebackEvents (pc stack output tag : BitVec 64) : List InstructionObservation :=
  stepEvents pc stack [[], traceReads stack [768#64, 776#64], [], traceReads stack [720#64, 728#64],
    [], [], [], traceWrites tag [0#64, 8#64], [], traceWrites output [8#64], [], traceWrites output [16#64], []]

set_option maxRecDepth 10500 in
set_option maxHeartbeats 5300000 in
theorem writeback_trace (s : State) (grants : WritebackAccess s) :
    decodedEvents writeResult s = writebackEvents s.pc s.sp (s.readReg64 .x23) (tagAddress s) := by
  obtain ⟨ha, hb, ma, mb, ta, tb, offset, count⟩ := grants
  simp only [tagAddress, Reg.x23, Reg.x24, Reg.x25, BitVec.add_assoc] at ta tb offset count
  simp (config := {decide := true}) [writeResult, addOffset, addRegisters, tagAddress, decodedEvents, writebackEvents,
    stepEvents, nextEvent, traceReads, traceWrites, instructionObservation, dataAccesses,
    execInstWithSvc, execAddSubImm, execAddSubShift, execLdp, execStp, execMoveWide, execStr,
    evalAddSub, evalLogical, addWithCarry64_add, State.readReg, State.writeReg, shiftVal, shift64,
    checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode, Memory.readSized,
    MemWidth.bytes, Reg.x0, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x23, Reg.x24, Reg.x25,
    ha, hb, ma, mb, ta, tb, offset, count, BitVec.add_assoc]

end Crypto.AES128GCMAE.ARM64
