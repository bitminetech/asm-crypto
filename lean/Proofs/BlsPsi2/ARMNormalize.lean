import Proofs.BlsPsi2.ARMSelectTrace
import Proofs.BlsPsi2.ARMInvocation

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.ChaCha20.ARM64 (execute)

def normalizePair : List Instr :=
  [.ldp .W64 false .x9 .x10 (.PostIndex .x11 16),
    bitwise .AND .x9 .x9 .x20,bitwise .AND .x10 .x10 .x20,
    .stp .W64 .x9 .x10 (.PostIndex .x12 16)]

def zeroPair : Instr := .stp .W64 .xzr .xzr (.PostIndex .x12 16)

def oneStart : List Instr :=
  [.adr false .x11 (BitVec.ofInt 64 (arm64OneDelta-276)),
    .addSubImm .W64 .ADD .x11 .x11 56 false, .addSubImm .W64 .ADD .x12 .x19 192 false]

def zeroStart : Instr := .addSubImm .W64 .ADD .x12 .x19 240 false

def clearStatus : Instr := .moveWide .W64 .MOVZ .x0 0 0

def normalizeCode : List Instr :=
  oneStart ++ normalizePair ++ normalizePair ++ normalizePair ++
    [zeroStart,zeroPair,zeroPair,zeroPair,clearStatus]

theorem normalize_decodes :
    checkStraightLine (routineImage arm64Instructions) 276 normalizeCode = true := by
  decide +kernel

structure NormalizePermits (s : State) : Prop where
  old0 : s.mem.canRead (s.readReg64 .x11) 8 = true
  old1 : s.mem.canRead (s.readReg64 .x11+8#64) 8 = true
  new0 : s.mem.canWrite (s.readReg64 .x12) 8 = true
  new1 : s.mem.canWrite (s.readReg64 .x12+8#64) 8 = true

def normalizeValues (s : State) : State :=
  let src := s.readReg64 .x11
  let dst := s.readReg64 .x12
  let mask := s.readReg64 .x20
  let lo := s.mem.read64 src &&& mask
  let hi := s.mem.read64 (src+8#64) &&& mask
  (((s.writeReg64 .x11 (src+16#64)).writeReg64 .x12 (dst+16#64)).writeReg64 .x9 lo
    |>.writeReg64 .x10 hi).setMem ((s.mem.write64 dst lo).write64 (dst+8#64) hi)
    |>.setPC (s.pc+16#64)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem normalize_pair (s : State) (rights : NormalizePermits s) :
    runDecoded normalizePair s = normalizeValues s := by
  obtain ⟨a,b,c,d⟩ := rights
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x11,Reg.x12] at a b c d
  simp (config := {decide := true}) [normalizePair,normalizeValues,runDecoded,execute,bitwise,
    execInstWithSvc,execLdp,execStp,execLogicalShift,evalLogical,shiftVal,shift64,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,evalAddrMode,State.setMem,Memory.readSized,Memory.writeSized,
    State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,State.setPC,
    RegFile.read,RegFile.write,Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x20,a,b,c,d,BitVec.add_assoc]
  funext r
  split <;> split <;> simp_all

def normalizePairEvents (pc sp src dst : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[⟨false,src,8⟩,⟨false,src+8#64,8⟩]⟩,
   ⟨pc+4#64,pc+8#64,sp,sp,[]⟩,⟨pc+8#64,pc+12#64,sp,sp,[]⟩,
   ⟨pc+12#64,pc+16#64,sp,sp,[⟨true,dst,8⟩,⟨true,dst+8#64,8⟩]⟩]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem normalize_pair_events (s : State) (rights : NormalizePermits s) :
    decodedEvents normalizePair s =
      normalizePairEvents s.pc s.sp (s.readReg64 .x11) (s.readReg64 .x12) := by
  obtain ⟨a,b,c,d⟩ := rights
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x11,Reg.x12] at a b c d
  simp (config := {decide := true}) [normalizePair,normalizePairEvents,decodedEvents,instructionObservation,
    dataAccesses,MemWidth.bytes,execute,bitwise,execInstWithSvc,execLdp,execStp,execLogicalShift,
    evalLogical,shiftVal,shift64,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
    State.setMem,Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.advancePC,State.setPC,RegFile.read,RegFile.write,
    Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x20,a,b,c,d,BitVec.add_assoc]

theorem zero_pair (s : State) (a : s.mem.canWrite (s.readReg64 .x12) 8 = true)
    (b : s.mem.canWrite (s.readReg64 .x12+8#64) 8 = true) :
    execute zeroPair s =
      ((s.writeReg64 .x12 (s.readReg64 .x12+16#64)).setMem
        ((s.mem.write64 (s.readReg64 .x12) 0).write64 (s.readReg64 .x12+8#64) 0)).advancePC := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x12] at a b
  simp (config := {decide := true}) [zeroPair,execute,execInstWithSvc,execStp,checkAddrSPAligned,
    checkRegSPAligned,AddrMode.baseReg,evalAddrMode,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,Memory.writeSized,RegFile.read,RegFile.write,Reg.x12,a,b]

end Crypto.BlsPsi2.ARM64
