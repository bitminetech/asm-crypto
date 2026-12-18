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

def sealState (s : CPU) : CPU :=
  let base := s.readReg64 .x22
  let n := s.readReg64 .x25
  let m := (s.mem.write8 (base+64+n) (n.truncate 8)).write64 (base+328) (n+1)
  let t := (s.writeReg64 .x9 (base+64)).writeReg64 .x25 (n+1)
  (t.setMem m).setPC (s.pc+16)

def sealEvents (s : CPU) : List InstructionObservation :=
  [⟨s.pc,s.pc+4,s.sp,s.sp,[]⟩,
   ⟨s.pc+4,s.pc+8,s.sp,s.sp,[⟨true,s.readReg64 .x22+64+s.readReg64 .x25,1⟩]⟩,
   ⟨s.pc+8,s.pc+12,s.sp,s.sp,[]⟩,
   ⟨s.pc+12,s.pc+16,s.sp,s.sp,[⟨true,s.readReg64 .x22+328,8⟩]⟩]

theorem seal_step (s : CPU)
    (p0 : s.mem.canWrite (s.readReg64 .x22+(64#64+s.readReg64 .x25)) 1 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x22+328#64) 8 = true) :
    runDecoded sealTag s = sealState s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1
  simp (config := {decide := true, maxDischargeDepth := 32}) [runDecoded,sealState,sealTag,execInstWithSvc,Arm64.State.readReg,Arm64.State.writeReg,
    Arm64.State.readReg64,Arm64.State.writeReg64,RegFile.read,RegFile.write,
    Arm64.State.advancePC,Arm64.State.setPC,BitVec.add_assoc,plus,execAddSubImm,evalAddSub,
    addWithCarry64_add,execStr,store64,extendVal,p0,p1,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.writeSized,MemWidth.bytes,
    Arm64.State.setMem]

theorem seal_events (s : CPU)
    (p0 : s.mem.canWrite (s.readReg64 .x22+(64#64+s.readReg64 .x25)) 1 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x22+328#64) 8 = true) :
    decodedEvents sealTag s = sealEvents s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1
  simp (config := {decide := true, maxDischargeDepth := 32}) [decodedEvents,sealEvents,instructionObservation,dataAccesses,sealTag,execInstWithSvc,
    Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,
    RegFile.read,RegFile.write,Arm64.State.advancePC,BitVec.add_assoc,plus,
    execAddSubImm,evalAddSub,addWithCarry64_add,execStr,store64,extendVal,p0,p1,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,Memory.writeSized,
    MemWidth.bytes,Arm64.State.setMem]

def putLenState (s : CPU) : CPU :=
  let p := s.readReg64 .x10
  let base := s.readReg64 .x22
  let n := s.readReg64 .x21
  let hi := ((((n.truncate 32).zeroExtend 64) >>> (8 : Nat)).truncate 32).zeroExtend 64
  let m := ((s.mem.write8 p (hi.truncate 8)).write8 (p+1) (n.truncate 8)).write8 (p+2) 0#8
  let t := (s.writeReg64 .x9 hi).writeReg64 .x10 (p+1)
  let t := (t.writeReg64 .x10 (p+2)).writeReg64 .x10 (p+3)
  let t := (t.writeReg64 .x11 (base+64)).writeReg64 .x12 (m.read64 (base+328))
  (t.setMem m).setPC (s.pc+24)

def putLenEvents (s : CPU) : List InstructionObservation :=
  [⟨s.pc,s.pc+4,s.sp,s.sp,[]⟩,
   ⟨s.pc+4,s.pc+8,s.sp,s.sp,[⟨true,s.readReg64 .x10,1⟩]⟩,
   ⟨s.pc+8,s.pc+12,s.sp,s.sp,[⟨true,s.readReg64 .x10+1,1⟩]⟩,
   ⟨s.pc+12,s.pc+16,s.sp,s.sp,[⟨true,s.readReg64 .x10+2,1⟩]⟩,
   ⟨s.pc+16,s.pc+20,s.sp,s.sp,[]⟩,
   ⟨s.pc+20,s.pc+24,s.sp,s.sp,[⟨false,s.readReg64 .x22+328,8⟩]⟩]

theorem putLen_step (s : CPU)
    (p0 : s.mem.canWrite (s.readReg64 .x10) 1 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x10+1#64) 1 = true)
    (p2 : s.mem.canWrite (s.readReg64 .x10+2#64) 1 = true)
    (p3 : s.mem.canRead (s.readReg64 .x22+328#64) 8 = true) :
    runDecoded putLength s = putLenState s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1 p2 p3
  simp (config := {decide := true, maxDischargeDepth := 32}) [runDecoded,putLenState,putLength,execInstWithSvc,Arm64.State.readReg,Arm64.State.writeReg,
    Arm64.State.readReg64,Arm64.State.writeReg64,RegFile.read,RegFile.write,
    Arm64.State.advancePC,Arm64.State.setPC,BitVec.add_assoc,plus,execAddSubImm,evalAddSub,
    addWithCarry64_add,put,execStr,canRead_write8,suffix,read64,execLdr,execBitfield,
    evalBitfield,Arm64.State.readReg32,p0,p1,p2,p3,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,Memory.readSized,Memory.writeSized,
    MemWidth.bytes,Arm64.State.setMem]

theorem putLen_events (s : CPU)
    (p0 : s.mem.canWrite (s.readReg64 .x10) 1 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x10+1#64) 1 = true)
    (p2 : s.mem.canWrite (s.readReg64 .x10+2#64) 1 = true)
    (p3 : s.mem.canRead (s.readReg64 .x22+328#64) 8 = true) :
    decodedEvents putLength s = putLenEvents s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1 p2 p3
  simp (config := {decide := true, maxDischargeDepth := 32}) [decodedEvents,putLenEvents,instructionObservation,dataAccesses,putLength,execInstWithSvc,
    Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,
    RegFile.read,RegFile.write,Arm64.State.advancePC,BitVec.add_assoc,plus,
    execAddSubImm,evalAddSub,addWithCarry64_add,put,execStr,canRead_write8,suffix,read64,
    execLdr,execBitfield,evalBitfield,Arm64.State.readReg32,p0,p1,p2,p3,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,Memory.readSized,
    Memory.writeSized,MemWidth.bytes,Arm64.State.setMem]

#print axioms seal_step
#print axioms seal_events
#print axioms putLen_step
#print axioms putLen_events

end Crypto.BlsXmd.ARM64
