import Proofs.BlsExpandMessageXmd.ARMPath

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
namespace Crypto.BlsExpandMessageXmd.ARM64

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported

open Crypto.BlsXmd hiding State
open Crypto.BlsXmd.ARM64 (outer addr Address fragment)
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents saveCode restoreCode)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted localInstruction)

def observations (pc sp target : Word) : List (List DataAccess) → List InstructionObservation
  | [] => [⟨pc,target,sp,sp,[]⟩]
  | a :: rest => ⟨pc,pc+4#64,sp,sp,a⟩ :: observations (pc+4#64) sp target rest

def load (a : Word) : List DataAccess := [⟨false,a,8⟩]

theorem length_events (s : State) (read : Readable s) :
    decodedEvents lengthGate s = observations s.pc s.sp (afterLength s).pc
      [load (s.readReg64 .x2),[],[]] := by
  rw [← length_effect s read.length]
  have hlength := read.length
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at hlength
  simp (config := {decide := true}) [lengthGate,observations,load,runDecoded,
    decodedEvents,instructionObservation,dataAccesses,Arm64.execInstWithSvc,
    Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg,Arm64.MemWidth.bytes,Arm64.execMoveWide,Arm64.execAddSubShift,
    Arm64.evalAddSub,Arm64.shiftVal,Arm64.shift64,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,Arm64.RegFile.read,
    Arm64.RegFile.write,State.advancePC,State.setPState,State.setPC,
    hlength]
  split <;> rfl

theorem counts_events (s : State) (read : Readable s) :
    decodedEvents countsGate s = observations s.pc s.sp (afterCounts s).pc
      [load (s.readReg64 .x0+16#64),load (s.readReg64 .x1+16#64),[]] := by
  rw [← counts_effect s read.msg read.dst]
  have hmsg := read.msg
  have hdst := read.dst
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at hmsg hdst
  simp (config := {decide := true}) [countsGate,observations,load,runDecoded,
    decodedEvents,instructionObservation,dataAccesses,Arm64.execInstWithSvc,
    Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg,Arm64.MemWidth.bytes,Arm64.execAddSubShift,Arm64.evalAddSub,
    Arm64.shiftVal,Arm64.shift64,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,
    State.advancePC,State.setPState,State.setPC,hmsg,
    hdst]
  split <;> rfl

theorem fixed_events (s : State) :
    decodedEvents fixedGate s = observations s.pc s.sp (afterFixed s).pc
      [[]] := by
  rw [← fixed_effect s]
  simp (config := {decide := true}) [fixedGate,observations,runDecoded,decodedEvents,
    instructionObservation,dataAccesses,Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,
    State.advancePC,State.setPState,State.setPC]
  split <;> rfl

theorem scratch_events (s : State) (read : Readable s) :
    decodedEvents scratchGate s = observations s.pc s.sp (afterScratch s).pc
      [load (s.readReg64 .x3),[]] := by
  rw [← scratch_effect s read.work]
  have hwork := read.work
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at hwork
  simp (config := {decide := true}) [scratchGate,observations,load,runDecoded,
    decodedEvents,instructionObservation,dataAccesses,Arm64.execInstWithSvc,
    Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg,Arm64.MemWidth.bytes,Arm64.execAddSubShift,Arm64.evalAddSub,
    Arm64.shiftVal,Arm64.shift64,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,
    State.advancePC,State.setPState,State.setPC,hwork]
  split <;> rfl

theorem output_events (s : State) (read : Readable s) :
    decodedEvents outputGate s = observations s.pc s.sp (afterOutput s).pc
      [[],load (s.readReg64 .x4),[]] := by
  rw [← output_effect s read.output]
  have houtput := read.output
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at houtput
  simp (config := {decide := true}) [outputGate,observations,load,runDecoded,
    decodedEvents,instructionObservation,dataAccesses,Arm64.execInstWithSvc,
    Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg,Arm64.MemWidth.bytes,Arm64.execAddSubImm,Arm64.execAddSubShift,
    Arm64.evalAddSub,Arm64.shiftVal,Arm64.shift64,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,Arm64.RegFile.read,
    Arm64.RegFile.write,State.advancePC,State.setPState,State.setPC,
    houtput]
  split <;> rfl

#print axioms length_events
#print axioms counts_events
#print axioms fixed_events
#print axioms scratch_events
#print axioms output_events

end Crypto.BlsExpandMessageXmd.ARM64
