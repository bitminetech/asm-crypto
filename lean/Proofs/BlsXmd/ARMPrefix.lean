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

def prefixState (s : CPU) : CPU :=
  let p := s.readReg64 .x26
  let lit := s.pc + 39348
  let a := s.mem.read64 lit
  let b := s.mem.read64 (lit+8)
  let m := (s.mem.write64 p a).write64 (p+8) b
  let c := m.read8 (lit+16)
  let t := (s.writeReg64 .x9 lit).writeReg64 .x10 a
  let t := (t.writeReg64 .x11 b).writeReg64 .x10 (c.zeroExtend 64)
  let t := (t.writeReg64 .x10 (p+17)).writeReg64 .x12 (s.readReg64 .x25)
  (t.setMem (m.write8 (p+16) c)).setPC (s.pc+28)

def prefixEvents (s : CPU) : List InstructionObservation :=
  [⟨s.pc,s.pc+4,s.sp,s.sp,[]⟩,
   ⟨s.pc+4,s.pc+8,s.sp,s.sp,[⟨false,s.pc+39348,8⟩,⟨false,s.pc+39356,8⟩]⟩,
   ⟨s.pc+8,s.pc+12,s.sp,s.sp,[⟨true,s.readReg64 .x26,8⟩,⟨true,s.readReg64 .x26+8,8⟩]⟩,
   ⟨s.pc+12,s.pc+16,s.sp,s.sp,[⟨false,s.pc+39364,1⟩]⟩,
   ⟨s.pc+16,s.pc+20,s.sp,s.sp,[⟨true,s.readReg64 .x26+16,1⟩]⟩,
   ⟨s.pc+20,s.pc+24,s.sp,s.sp,[]⟩,
   ⟨s.pc+24,s.pc+28,s.sp,s.sp,[]⟩]

theorem prefix_step (s : CPU)
    (p0 : s.mem.canRead (s.pc+39348#64) 8 = true)
    (p1 : s.mem.canRead (s.pc+39356#64) 8 = true)
    (p2 : s.mem.canRead (s.pc+39364#64) 1 = true)
    (p3 : s.mem.canWrite (s.readReg64 .x26) 8 = true)
    (p4 : s.mem.canWrite (s.readReg64 .x26+8#64) 8 = true)
    (p5 : s.mem.canWrite (s.readReg64 .x26+16#64) 1 = true) :
    runDecoded longTag s = prefixState s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p3 p4 p5
  simp (config := {decide := true, maxDischargeDepth := 32}) [runDecoded,prefixState,longTag,execInstWithSvc,Arm64.State.readReg,Arm64.State.writeReg,
    Arm64.State.readReg64,Arm64.State.writeReg64,RegFile.read,RegFile.write,
    Arm64.State.advancePC,Arm64.State.setPC,BitVec.add_assoc,plus,execAddSubImm,evalAddSub,
    addWithCarry64_add,move,execLogicalShift,evalLogical,shiftVal,shift64,execLdp,execStp,
    execStr,execLdr,canRead_write64,p0,p1,p2,p3,p4,p5,evalAddrMode,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,Memory.readSized,Memory.writeSized,
    MemWidth.bytes,Arm64.State.setMem]

theorem prefix_events (s : CPU)
    (p0 : s.mem.canRead (s.pc+39348#64) 8 = true)
    (p1 : s.mem.canRead (s.pc+39356#64) 8 = true)
    (p2 : s.mem.canRead (s.pc+39364#64) 1 = true)
    (p3 : s.mem.canWrite (s.readReg64 .x26) 8 = true)
    (p4 : s.mem.canWrite (s.readReg64 .x26+8#64) 8 = true)
    (p5 : s.mem.canWrite (s.readReg64 .x26+16#64) 1 = true) :
    decodedEvents longTag s = prefixEvents s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p3 p4 p5
  simp (config := {decide := true, maxDischargeDepth := 32}) [decodedEvents,prefixEvents,instructionObservation,dataAccesses,longTag,execInstWithSvc,
    Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,
    RegFile.read,RegFile.write,Arm64.State.advancePC,BitVec.add_assoc,plus,
    execAddSubImm,evalAddSub,addWithCarry64_add,move,execLogicalShift,evalLogical,shiftVal,
    shift64,execLdp,execStp,execStr,execLdr,canRead_write64,p0,p1,p2,p3,
    p4,p5,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,Memory.readSized,
    Memory.writeSized,MemWidth.bytes,Arm64.State.setMem]

#print axioms prefix_step
#print axioms prefix_events

end Crypto.BlsXmd.ARM64
