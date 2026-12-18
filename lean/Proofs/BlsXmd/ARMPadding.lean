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

def padState (s : CPU) : CPU :=
  let p := s.readReg64 .x26
  let m := writeWords s.mem p (fun _ => 0#64) 8
  let t := (s.writeReg64 .x12 p).writeReg64 .x12 (p+16)
  let t := (t.writeReg64 .x12 (p+32)).writeReg64 .x12 (p+48)
  ((t.writeReg64 .x12 (p+64)).setMem m).setPC (s.pc+20)

def padEvents (s : CPU) : List InstructionObservation :=
  [⟨s.pc,s.pc+4,s.sp,s.sp,[]⟩,
   ⟨s.pc+4,s.pc+8,s.sp,s.sp,[⟨true,s.readReg64 .x26,8⟩,⟨true,s.readReg64 .x26+8,8⟩]⟩,
   ⟨s.pc+8,s.pc+12,s.sp,s.sp,[⟨true,s.readReg64 .x26+16,8⟩,⟨true,s.readReg64 .x26+24,8⟩]⟩,
   ⟨s.pc+12,s.pc+16,s.sp,s.sp,[⟨true,s.readReg64 .x26+32,8⟩,⟨true,s.readReg64 .x26+40,8⟩]⟩,
   ⟨s.pc+16,s.pc+20,s.sp,s.sp,[⟨true,s.readReg64 .x26+48,8⟩,⟨true,s.readReg64 .x26+56,8⟩]⟩]

theorem pad_step (s : CPU)
    (p0 : s.mem.canWrite (s.readReg64 .x26) 8 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x26+8#64) 8 = true)
    (p2 : s.mem.canWrite (s.readReg64 .x26+16#64) 8 = true)
    (p3 : s.mem.canWrite (s.readReg64 .x26+24#64) 8 = true)
    (p4 : s.mem.canWrite (s.readReg64 .x26+32#64) 8 = true)
    (p5 : s.mem.canWrite (s.readReg64 .x26+40#64) 8 = true)
    (p6 : s.mem.canWrite (s.readReg64 .x26+48#64) 8 = true)
    (p7 : s.mem.canWrite (s.readReg64 .x26+56#64) 8 = true) :
    runDecoded zeroPad s = padState s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1 p2 p3 p4 p5 p6 p7
  simp (config := {decide := true, maxDischargeDepth := 32}) [runDecoded,padState,zeroPad,execInstWithSvc,Arm64.State.readReg,Arm64.State.writeReg,
    Arm64.State.readReg64,Arm64.State.writeReg64,RegFile.read,RegFile.write,
    Arm64.State.advancePC,Arm64.State.setPC,BitVec.add_assoc,plus,execAddSubImm,evalAddSub,
    addWithCarry64_add,execStp,zeroPair,writeWords,p0,p1,p2,p3,p4,p5,p6,p7,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,Memory.writeSized,
    MemWidth.bytes,Arm64.State.setMem]

theorem pad_events (s : CPU)
    (p0 : s.mem.canWrite (s.readReg64 .x26) 8 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x26+8#64) 8 = true)
    (p2 : s.mem.canWrite (s.readReg64 .x26+16#64) 8 = true)
    (p3 : s.mem.canWrite (s.readReg64 .x26+24#64) 8 = true)
    (p4 : s.mem.canWrite (s.readReg64 .x26+32#64) 8 = true)
    (p5 : s.mem.canWrite (s.readReg64 .x26+40#64) 8 = true)
    (p6 : s.mem.canWrite (s.readReg64 .x26+48#64) 8 = true)
    (p7 : s.mem.canWrite (s.readReg64 .x26+56#64) 8 = true) :
    decodedEvents zeroPad s = padEvents s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1 p2 p3 p4 p5 p6 p7
  simp (config := {decide := true, maxDischargeDepth := 32}) [decodedEvents,padEvents,instructionObservation,dataAccesses,zeroPad,execInstWithSvc,
    Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,
    RegFile.read,RegFile.write,Arm64.State.advancePC,BitVec.add_assoc,plus,
    execAddSubImm,evalAddSub,addWithCarry64_add,execStp,zeroPair,p0,p1,p2,p3,p4,p5,
    p6,p7,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.writeSized,MemWidth.bytes,Arm64.State.setMem]

def beginBlockState (s : CPU) : CPU :=
  let p := s.readReg64 .x22
  let dst := p + 360
  let before := (s.mem.write64 dst (s.mem.read64 p)).write64 (dst+8) (s.mem.read64 (p+8))
  let a := before.read64 (p+16)
  let b := before.read64 (p+24)
  let after := (before.write64 (dst+16) a).write64 (dst+24) b
  let t := (s.writeReg64 .x11 p).writeReg64 .x12 dst
  let t := t.writeReg64 .x11 (p+16)
  let t := (t.writeReg64 .x9 (s.mem.read64 p)).writeReg64 .x10 (s.mem.read64 (p+8))
  let t := (t.writeReg64 .x12 (dst+16)).writeReg64 .x11 (p+32)
  let t := (t.writeReg64 .x9 a).writeReg64 .x10 b
  let t := t.writeReg64 .x12 (dst+32)
  let t := (t.writeReg64 .x27 1#64).writeReg64 .x28 0#64
  (t.setMem after).setPC (s.pc+32)

def beginBlockEvents (s : CPU) : List InstructionObservation :=
  [⟨s.pc,s.pc+4,s.sp,s.sp,[]⟩,
   ⟨s.pc+4,s.pc+8,s.sp,s.sp,[]⟩,
   ⟨s.pc+8,s.pc+12,s.sp,s.sp,[⟨false,s.readReg64 .x22,8⟩,⟨false,s.readReg64 .x22+8,8⟩]⟩,
   ⟨s.pc+12,s.pc+16,s.sp,s.sp,[⟨true,s.readReg64 .x22+360,8⟩,⟨true,s.readReg64 .x22+368,8⟩]⟩,
   ⟨s.pc+16,s.pc+20,s.sp,s.sp,[⟨false,s.readReg64 .x22+16,8⟩,⟨false,s.readReg64 .x22+24,8⟩]⟩,
   ⟨s.pc+20,s.pc+24,s.sp,s.sp,[⟨true,s.readReg64 .x22+376,8⟩,⟨true,s.readReg64 .x22+384,8⟩]⟩,
   ⟨s.pc+24,s.pc+28,s.sp,s.sp,[]⟩,
   ⟨s.pc+28,s.pc+32,s.sp,s.sp,[]⟩]

theorem beginBlock_step (s : CPU)
    (p0 : s.mem.canRead (s.readReg64 .x22) 8 = true)
    (p1 : s.mem.canRead (s.readReg64 .x22+8#64) 8 = true)
    (p2 : s.mem.canRead (s.readReg64 .x22+16#64) 8 = true)
    (p3 : s.mem.canRead (s.readReg64 .x22+24#64) 8 = true)
    (p4 : s.mem.canWrite (s.readReg64 .x22+360#64) 8 = true)
    (p5 : s.mem.canWrite (s.readReg64 .x22+368#64) 8 = true)
    (p6 : s.mem.canWrite (s.readReg64 .x22+376#64) 8 = true)
    (p7 : s.mem.canWrite (s.readReg64 .x22+384#64) 8 = true) :
    runDecoded firstBlock s = beginBlockState s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1 p2 p3 p4 p5 p6 p7
  simp (config := {decide := true, maxDischargeDepth := 32}) [runDecoded,beginBlockState,firstBlock,execInstWithSvc,Arm64.State.readReg,
    Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,RegFile.read,
    RegFile.write,Arm64.State.advancePC,Arm64.State.setPC,BitVec.add_assoc,plus,execAddSubImm,
    evalAddSub,addWithCarry64_add,execStp,execLdp,canRead_write64,seedPair,constant,
    execMoveWide,p0,p1,p2,p3,p4,p5,p6,p7,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
    AddrMode.baseReg,Memory.readSized,Memory.writeSized,MemWidth.bytes,Arm64.State.setMem]

theorem beginBlock_events (s : CPU)
    (p0 : s.mem.canRead (s.readReg64 .x22) 8 = true)
    (p1 : s.mem.canRead (s.readReg64 .x22+8#64) 8 = true)
    (p2 : s.mem.canRead (s.readReg64 .x22+16#64) 8 = true)
    (p3 : s.mem.canRead (s.readReg64 .x22+24#64) 8 = true)
    (p4 : s.mem.canWrite (s.readReg64 .x22+360#64) 8 = true)
    (p5 : s.mem.canWrite (s.readReg64 .x22+368#64) 8 = true)
    (p6 : s.mem.canWrite (s.readReg64 .x22+376#64) 8 = true)
    (p7 : s.mem.canWrite (s.readReg64 .x22+384#64) 8 = true) :
    decodedEvents firstBlock s = beginBlockEvents s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1 p2 p3 p4 p5 p6 p7
  simp (config := {decide := true, maxDischargeDepth := 32}) [decodedEvents,beginBlockEvents,instructionObservation,dataAccesses,firstBlock,
    execInstWithSvc,Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.readReg64,
    Arm64.State.writeReg64,RegFile.read,RegFile.write,Arm64.State.advancePC,
    BitVec.add_assoc,plus,execAddSubImm,evalAddSub,addWithCarry64_add,execStp,execLdp,
    canRead_write64,seedPair,constant,execMoveWide,p0,p1,p2,p3,p4,p5,p6,p7,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,Memory.readSized,Memory.writeSized,
    MemWidth.bytes,Arm64.State.setMem]

def indexState (s : CPU) : CPU :=
  let p := s.readReg64 .x26
  let base := s.readReg64 .x22
  let m := s.mem.write8 (p+32) ((s.readReg64 .x27).truncate 8)
  let t := s.writeReg64 .x10 (p+32)
  let t := (t.writeReg64 .x10 (p+33)).writeReg64 .x11 (base+64)
  ((t.writeReg64 .x12 (m.read64 (base+328))).setMem m).setPC (s.pc+16)

def indexEvents (s : CPU) : List InstructionObservation :=
  [⟨s.pc,s.pc+4,s.sp,s.sp,[]⟩,
   ⟨s.pc+4,s.pc+8,s.sp,s.sp,[⟨true,s.readReg64 .x26+32,1⟩]⟩,
   ⟨s.pc+8,s.pc+12,s.sp,s.sp,[]⟩,
   ⟨s.pc+12,s.pc+16,s.sp,s.sp,[⟨false,s.readReg64 .x22+328,8⟩]⟩]

theorem index_step (s : CPU)
    (p0 : s.mem.canWrite (s.readReg64 .x26+32#64) 1 = true)
    (p1 : s.mem.canRead (s.readReg64 .x22+328#64) 8 = true) :
    runDecoded putIndex s = indexState s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1
  simp (config := {decide := true, maxDischargeDepth := 32}) [runDecoded,indexState,putIndex,execInstWithSvc,Arm64.State.readReg,Arm64.State.writeReg,
    Arm64.State.readReg64,Arm64.State.writeReg64,RegFile.read,RegFile.write,
    Arm64.State.advancePC,Arm64.State.setPC,BitVec.add_assoc,plus,execAddSubImm,evalAddSub,
    addWithCarry64_add,put,execStr,canRead_write8,suffix,read64,execLdr,p0,p1,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,Memory.readSized,Memory.writeSized,
    MemWidth.bytes,Arm64.State.setMem]

theorem index_events (s : CPU)
    (p0 : s.mem.canWrite (s.readReg64 .x26+32#64) 1 = true)
    (p1 : s.mem.canRead (s.readReg64 .x22+328#64) 8 = true) :
    decodedEvents putIndex s = indexEvents s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1
  simp (config := {decide := true, maxDischargeDepth := 32}) [decodedEvents,indexEvents,instructionObservation,dataAccesses,putIndex,execInstWithSvc,
    Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,
    RegFile.read,RegFile.write,Arm64.State.advancePC,BitVec.add_assoc,plus,
    execAddSubImm,evalAddSub,addWithCarry64_add,put,execStr,canRead_write8,suffix,read64,
    execLdr,p0,p1,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.readSized,Memory.writeSized,MemWidth.bytes,Arm64.State.setMem]

#print axioms pad_step
#print axioms pad_events
#print axioms beginBlock_step
#print axioms beginBlock_events
#print axioms index_step
#print axioms index_events

end Crypto.BlsXmd.ARM64
