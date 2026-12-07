import Proofs.BlsPsi2.ARMLoop
import Proofs.BlsPsi2.ARMCode
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.BlsPsi2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

def gather : List Instr :=
  [.ldp .W64 false .x10 .x11 (.PostIndex .x12 16),
    bitwise .ORR .x9 .x9 .x10, bitwise .ORR .x9 .x9 .x11]

def gatherEffect (s : State) : State :=
  let src := s.readReg64 .x12
  let a := s.mem.read64 src
  let b := s.mem.read64 (src+8#64)
  ((s.writeReg64 .x12 (src+16#64)).writeReg64 .x10 a |>.writeReg64 .x11 b
    |>.writeReg64 .x9 ((s.readReg64 .x9 ||| a) ||| b)).setPC (s.pc+12#64)

theorem gather_decoded (i : Fin 6) :
    checkStraightLine (routineImage arm64Instructions) (44+12*i.val) gather = true := by
  rcases i with ⟨i,hi⟩
  change checkStraightLine (routineImage arm64Instructions) (44+12*i) gather = true
  interval_cases i <;> clear hi <;> decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem gather_effect (s : State)
    (a : s.mem.canRead (s.readReg64 .x12) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x12+8#64) 8 = true) :
    runDecoded gather s = gatherEffect s := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x12] at a b
  simp (config := {decide := true}) [gather,gatherEffect,runDecoded,execute,bitwise,
    execInstWithSvc,execLdp,execLogicalShift,evalLogical,shiftVal,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,State.setMem,
    Memory.readSized,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,State.setPC,RegFile.read,RegFile.write,a,b,BitVec.add_assoc]

  funext i
  by_cases h : i = 9#5 <;> simp [h]

def gatherEvents (pc sp src : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[⟨false,src,8⟩,⟨false,src+8#64,8⟩]⟩,
   ⟨pc+4#64,pc+8#64,sp,sp,[]⟩,⟨pc+8#64,pc+12#64,sp,sp,[]⟩]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem gather_events (s : State)
    (a : s.mem.canRead (s.readReg64 .x12) 8 = true)
    (b : s.mem.canRead (s.readReg64 .x12+8#64) 8 = true) :
    decodedEvents gather s = gatherEvents s.pc s.sp (s.readReg64 .x12) := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read,Reg.x12] at a b
  simp (config := {decide := true}) [gather,gatherEvents,decodedEvents,instructionObservation,
    dataAccesses,MemWidth.bytes,bitwise,execInstWithSvc,execLdp,execLogicalShift,evalLogical,
    shiftVal,shift64,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,
    State.setMem,Memory.readSized,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,State.setPC,RegFile.read,RegFile.write,a,b,BitVec.add_assoc]

end Crypto.BlsPsi2.ARM64
