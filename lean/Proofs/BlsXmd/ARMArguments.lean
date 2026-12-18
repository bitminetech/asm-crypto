import Proofs.BlsXmd.ARMProgram

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

def argState (s : CPU) : CPU :=
  let n := s.mem.read64 (s.readReg64 .x2)
  let out := s.readReg64 .x4
  let m := (s.mem.write64 (out+8) 24#64).write64 (out+16) n
  let t := (s.writeReg64 .x19 (s.readReg64 .x0)).writeReg64 .x20 (s.readReg64 .x1)
  let t := (t.writeReg64 .x21 n).writeReg64 .x22 (s.readReg64 .x3+8)
  let t := (t.writeReg64 .x23 (out+24)).writeReg64 .x9 24#64
  (t.setMem m).setPC (s.pc+28)

def argEvents (s : CPU) : List InstructionObservation :=
  [⟨s.pc,s.pc+4,s.sp,s.sp,[]⟩,
   ⟨s.pc+4,s.pc+8,s.sp,s.sp,[]⟩,
   ⟨s.pc+8,s.pc+12,s.sp,s.sp,[⟨false,s.readReg64 .x2,8⟩]⟩,
   ⟨s.pc+12,s.pc+16,s.sp,s.sp,[]⟩,
   ⟨s.pc+16,s.pc+20,s.sp,s.sp,[]⟩,
   ⟨s.pc+20,s.pc+24,s.sp,s.sp,[]⟩,
   ⟨s.pc+24,s.pc+28,s.sp,s.sp,[⟨true,s.readReg64 .x4+8,8⟩,⟨true,s.readReg64 .x4+16,8⟩]⟩]

theorem arg_step (s : CPU)
    (p0 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x4+8#64) 8 = true)
    (p2 : s.mem.canWrite (s.readReg64 .x4+16#64) 8 = true) :
    runDecoded arguments s = argState s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1 p2
  simp (config := {decide := true, maxDischargeDepth := 32}) [runDecoded,argState,arguments,execInstWithSvc,Arm64.State.readReg,Arm64.State.writeReg,
    Arm64.State.readReg64,Arm64.State.writeReg64,RegFile.read,RegFile.write,
    Arm64.State.advancePC,Arm64.State.setPC,BitVec.add_assoc,move,execLogicalShift,evalLogical,
    shiftVal,shift64,read64,execLdr,plus,execAddSubImm,evalAddSub,addWithCarry64_add,constant,
    execMoveWide,execStp,p0,p1,p2,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,Memory.readSized,Memory.writeSized,MemWidth.bytes,Arm64.State.setMem]

theorem arg_events (s : CPU)
    (p0 : s.mem.canRead (s.readReg64 .x2) 8 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x4+8#64) 8 = true)
    (p2 : s.mem.canWrite (s.readReg64 .x4+16#64) 8 = true) :
    decodedEvents arguments s = argEvents s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1 p2
  simp (config := {decide := true, maxDischargeDepth := 32}) [decodedEvents,argEvents,instructionObservation,dataAccesses,arguments,execInstWithSvc,
    Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,
    RegFile.read,RegFile.write,Arm64.State.advancePC,BitVec.add_assoc,move,
    execLogicalShift,evalLogical,shiftVal,shift64,read64,execLdr,plus,execAddSubImm,evalAddSub,
    addWithCarry64_add,constant,execMoveWide,execStp,p0,p1,p2,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.readSized,Memory.writeSized,MemWidth.bytes,
    Arm64.State.setMem]

def messageState (s : CPU) : CPU :=
  let ptr := s.readReg64 .x19
  let off := s.mem.read64 (ptr+8)
  let count := s.mem.read64 (ptr+16)
  let t := (s.writeReg64 .x10 (s.readReg64 .x26+64)).writeReg64 .x11 off
  ((t.writeReg64 .x12 count).writeReg64 .x11 (ptr+off)).setPC (s.pc+12)

def messageEvents (s : CPU) : List InstructionObservation :=
  [⟨s.pc,s.pc+4,s.sp,s.sp,[]⟩,
   ⟨s.pc+4,s.pc+8,s.sp,s.sp,[⟨false,s.readReg64 .x19+8,8⟩,⟨false,s.readReg64 .x19+16,8⟩]⟩,
   ⟨s.pc+8,s.pc+12,s.sp,s.sp,[]⟩]

theorem message_step (s : CPU)
    (p0 : s.mem.canRead (s.readReg64 .x19+8#64) 8 = true)
    (p1 : s.mem.canRead (s.readReg64 .x19+16#64) 8 = true) :
    runDecoded loadMessage s = messageState s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1
  simp (config := {decide := true, maxDischargeDepth := 32}) [runDecoded,messageState,loadMessage,execInstWithSvc,Arm64.State.readReg,
    Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,RegFile.read,
    RegFile.write,Arm64.State.advancePC,Arm64.State.setPC,BitVec.add_assoc,plus,execAddSubImm,
    evalAddSub,addWithCarry64_add,execLdp,sumReg,execAddSubShift,shiftVal,shift64,p0,p1,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,Memory.readSized,
    MemWidth.bytes]

theorem message_events (s : CPU)
    (p0 : s.mem.canRead (s.readReg64 .x19+8#64) 8 = true)
    (p1 : s.mem.canRead (s.readReg64 .x19+16#64) 8 = true) :
    decodedEvents loadMessage s = messageEvents s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1
  simp (config := {decide := true, maxDischargeDepth := 32}) [decodedEvents,messageEvents,instructionObservation,dataAccesses,loadMessage,execInstWithSvc,
    Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,
    RegFile.read,RegFile.write,Arm64.State.advancePC,BitVec.add_assoc,plus,
    execAddSubImm,evalAddSub,addWithCarry64_add,execLdp,sumReg,execAddSubShift,shiftVal,shift64,
    p0,p1,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,Memory.readSized,
    MemWidth.bytes]

#print axioms arg_step
#print axioms arg_events
#print axioms message_step
#print axioms message_events

end Crypto.BlsXmd.ARM64
