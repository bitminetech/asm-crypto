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

def HashSite.count (site : HashSite) (s : CPU) : Address :=
  match site with
  | .dst => s.readReg64 .x25 + 17
  | _ => s.readReg64 .x10 - s.readReg64 .x26

def headerMem (m : Memory) (p n : Address) :=
  ((m.write64 p (n+24)).write64 (p+8) 24#64).write64 (p+16) n

def packetState (site : HashSite) (s : CPU) : CPU :=
  let n := site.count s
  let p := s.readReg64 .x22 + 336
  let t := (s.writeReg64 .x13 n).writeReg64 .x0 p
  let t := (t.writeReg64 .x10 24#64).writeReg64 .x11 (n+24)
  let t := t.setMem (headerMem s.mem p n)
  (t.writeReg64 .x1 (s.readReg64 .x22+site.result.zeroExtend 64)).setPC (s.pc+28)

def packetEvents (s : CPU) : List InstructionObservation :=
  [⟨s.pc,s.pc+4,s.sp,s.sp,[]⟩,
   ⟨s.pc+4,s.pc+8,s.sp,s.sp,[]⟩,
   ⟨s.pc+8,s.pc+12,s.sp,s.sp,[]⟩,
   ⟨s.pc+12,s.pc+16,s.sp,s.sp,[]⟩,
   ⟨s.pc+16,s.pc+20,s.sp,s.sp,[⟨true,s.readReg64 .x22+336,8⟩,⟨true,s.readReg64 .x22+344,8⟩]⟩,
   ⟨s.pc+20,s.pc+24,s.sp,s.sp,[⟨true,s.readReg64 .x22+352,8⟩]⟩,
   ⟨s.pc+24,s.pc+28,s.sp,s.sp,[]⟩]

theorem packet_step (site : HashSite) (s : CPU)
    (p0 : s.mem.canWrite (s.readReg64 .x22+336#64) 8 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x22+344#64) 8 = true)
    (p2 : s.mem.canWrite (s.readReg64 .x22+352#64) 8 = true) :
    runDecoded site.setup s = packetState site s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1 p2
  cases site <;> simp (config := {decide := true, maxDischargeDepth := 32}) [runDecoded,packetState,HashSite.setup,HashSite.measure,HashSite.result,HashSite.count,headerMem,
    execInstWithSvc,Arm64.State.readReg,Arm64.State.writeReg,Arm64.State.readReg64,
    Arm64.State.writeReg64,RegFile.read,RegFile.write,Arm64.State.advancePC,Arm64.State.setPC,
    BitVec.add_assoc,plus,execAddSubImm,evalAddSub,addWithCarry64_add,execAddSubShift,
    shiftVal,shift64,constant,execMoveWide,execStp,store64,execStr,addWithCarry64_sub,p0,p1,p2,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.writeSized,MemWidth.bytes,Arm64.State.setMem]

theorem packet_events (site : HashSite) (s : CPU)
    (p0 : s.mem.canWrite (s.readReg64 .x22+336#64) 8 = true)
    (p1 : s.mem.canWrite (s.readReg64 .x22+344#64) 8 = true)
    (p2 : s.mem.canWrite (s.readReg64 .x22+352#64) 8 = true) :
    decodedEvents site.setup s = packetEvents s := by
  simp (config := {decide := true}) [Arm64.State.readReg64,RegFile.read] at p0 p1 p2
  cases site <;> simp (config := {decide := true, maxDischargeDepth := 32}) [decodedEvents,packetEvents,instructionObservation,dataAccesses,HashSite.setup,HashSite.measure,
    HashSite.result,execInstWithSvc,Arm64.State.readReg,
    Arm64.State.writeReg,Arm64.State.readReg64,Arm64.State.writeReg64,RegFile.read,
    RegFile.write,Arm64.State.advancePC,BitVec.add_assoc,plus,execAddSubImm,
    evalAddSub,addWithCarry64_add,execAddSubShift,shiftVal,shift64,constant,execMoveWide,
    execStp,store64,execStr,addWithCarry64_sub,p0,p1,p2,evalAddrMode,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,Memory.writeSized,MemWidth.bytes,
    Arm64.State.setMem]

#print axioms packet_step
#print axioms packet_events

end Crypto.BlsXmd.ARM64
