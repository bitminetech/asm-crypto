import Proofs.BlsHashToG2Point.ARMCode
import Proofs.BlsXmd.ARMProgram

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000

namespace Crypto.BlsHashToG2Point.ARM64

open Arm64 hiding State
open Crypto.ARM64.Imported
open Crypto.BlsXmd.ARM64 (constant plus read64 store64 sumReg)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
local notation "CPU" => Arm64.State

def header : List Instr := [
  constant .x9 256, constant .x10 280, .stp .W64 .x9 .x10 (.Offset .x21 0),
  read64 .x9 .x0 16, read64 .x10 .x1 16, sumReg .x9 .x9 .x10,
  plus .x9 .x9 696, plus .x3 .x21 1704, store64 .x9 .x3 0, plus .x4 .x21 8]

theorem header_shape : slice 36 76 = header := by decide +kernel

def headerState (s : CPU) : CPU :=
  let w := s.readReg64 .x21
  let m := (s.mem.write64 w 256).write64 (w+8) 280
  let a := m.read64 (s.readReg64 .x0 + 16)
  let b := m.read64 (s.readReg64 .x1 + 16)
  let n := a + b + 696
  let u := (s.writeReg64 .x9 256).writeReg64 .x10 280
  let v := (u.writeReg64 .x9 a).writeReg64 .x10 b
  let t := ((v.writeReg64 .x9 (a+b)).writeReg64 .x9 n).writeReg64 .x3 (w+1704)
  (((t.writeReg64 .x4 (w+8)).setMem (m.write64 (w+1704) n))).setPC (s.pc+40)

def headerEvents (s : CPU) : List InstructionObservation :=
  let w := s.readReg64 .x21
  [⟨s.pc,s.pc+4,s.sp,s.sp,[]⟩,
   ⟨s.pc+4,s.pc+8,s.sp,s.sp,[]⟩,
   ⟨s.pc+8,s.pc+12,s.sp,s.sp,[⟨true,w,8⟩,⟨true,w+8,8⟩]⟩,
   ⟨s.pc+12,s.pc+16,s.sp,s.sp,[⟨false,s.readReg64 .x0+16,8⟩]⟩,
   ⟨s.pc+16,s.pc+20,s.sp,s.sp,[⟨false,s.readReg64 .x1+16,8⟩]⟩,
   ⟨s.pc+20,s.pc+24,s.sp,s.sp,[]⟩,
   ⟨s.pc+24,s.pc+28,s.sp,s.sp,[]⟩,
   ⟨s.pc+28,s.pc+32,s.sp,s.sp,[]⟩,
   ⟨s.pc+32,s.pc+36,s.sp,s.sp,[⟨true,w+1704,8⟩]⟩,
   ⟨s.pc+36,s.pc+40,s.sp,s.sp,[]⟩]

theorem header_step (s : CPU)
    (p0 : s.mem.canWrite (s.readReg64 .x21) 8 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x21+8#64) 8 = true)
    (p2 : s.mem.canRead (s.readReg64 .x0+16#64) 8 = true)
    (p3 : s.mem.canRead (s.readReg64 .x1+16#64) 8 = true)
    (p4 : s.mem.canWrite (s.readReg64 .x21+1704#64) 8 = true) :
    runDecoded header s = headerState s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1 p2 p3 p4
  simp (config := {decide := true, maxDischargeDepth := 32}) [runDecoded,headerState,header,execInstWithSvc,
    Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,
    RegFile.read,RegFile.write,Arm64.State.advancePC,Arm64.State.setPC,BitVec.add_assoc,
    plus,execAddSubImm,evalAddSub,addWithCarry64_add,sumReg,execAddSubShift,
    shiftVal,shift64,constant,execMoveWide,execStp,store64,read64,execStr,execLdr,
    canRead_write64,p0,p1,p2,p3,p4,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,Memory.readSized,Memory.writeSized,MemWidth.bytes,Arm64.State.setMem]

theorem header_events (s : CPU)
    (p0 : s.mem.canWrite (s.readReg64 .x21) 8 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x21+8#64) 8 = true)
    (p2 : s.mem.canRead (s.readReg64 .x0+16#64) 8 = true)
    (p3 : s.mem.canRead (s.readReg64 .x1+16#64) 8 = true)
    (p4 : s.mem.canWrite (s.readReg64 .x21+1704#64) 8 = true) :
    decodedEvents header s = headerEvents s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1 p2 p3 p4
  simp (config := {decide := true, maxDischargeDepth := 32}) [decodedEvents,headerEvents,instructionObservation,dataAccesses,header,execInstWithSvc,
    Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,
    RegFile.read,RegFile.write,Arm64.State.advancePC,BitVec.add_assoc,
    plus,execAddSubImm,evalAddSub,addWithCarry64_add,sumReg,execAddSubShift,
    shiftVal,shift64,constant,execMoveWide,execStp,store64,read64,execStr,execLdr,
    canRead_write64,p0,p1,p2,p3,p4,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,Memory.readSized,Memory.writeSized,MemWidth.bytes,Arm64.State.setMem]

#print axioms header_shape
#print axioms header_step
#print axioms header_events

end Crypto.BlsHashToG2Point.ARM64
