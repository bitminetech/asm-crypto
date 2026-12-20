import Proofs.BlsFastAggregateVerifyCached.ARMCode
import Proofs.BlsExpandMessageXmd.ARMEvents

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6500000
namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Crypto.BlsFastAggregateVerifyCached.Image

open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

def gate : List Instr := [
  .ldr .W64 .X64 false .x9 (.Offset .x3 16),
  .addSubImm .W64 .ADD .x9 .x9 0 false,
  .addSubImm .W64 .ADD .x9 .x9 2 true,
  .ldr .W64 .X64 false .x10 (.Offset .x5 0),
  .addSubShift .W64 .SUBS .xzr .x10 .x9 .LSL 0,
  .bCond .CC 648]

theorem gate_checked : checkStraightLine (routineImage arm64Instructions) 32 gate = true := by
  decide +kernel

def needed (s : State) :=
  s.mem.read64 (s.readReg64 .x3 + 16#64) + 8192#64

def capacity (s : State) := s.mem.read64 (s.readReg64 .x5)

def afterGate (s : State) :=
  let a := s.mem.read64 (s.readReg64 .x3 + 16#64)
  let t := ((s.writeReg64 .x9 a).writeReg64 .x9 a).writeReg64 .x9 (needed s)
  ((t.writeReg64 .x10 (capacity s)).setPState
    (Arm64.AddWithCarry64 (capacity s) (~~~(needed s)) true).2).setPC
    (s.pc + if (capacity s).toNat < (needed s).toNat then 668#64 else 24#64)

theorem gate_effect (s : State)
    (d : s.mem.canRead (s.readReg64 .x3 + 16#64) 8 = true)
    (w : s.mem.canRead (s.readReg64 .x5) 8 = true) : runDecoded gate s = afterGate s := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at d w
  simp (config := {decide := true}) [gate,afterGate,needed,capacity,runDecoded,
    Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Memory.readSized,d,w,
    Arm64.execAddSubShift,Arm64.execAddSubImm,Arm64.shiftVal,Arm64.shift64,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,addWithCarry64_add,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPState,
    State.setPC,Arm64.ConditionHolds,carry64_sub_ge,BitVec.add_assoc]
  split <;> rfl

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

theorem gate_events (s : State)
    (d : s.mem.canRead (s.readReg64 .x3 + 16#64) 8 = true)
    (w : s.mem.canRead (s.readReg64 .x5) 8 = true) :
    decodedEvents gate s = observations s.pc s.sp (afterGate s).pc
      [load (s.readReg64 .x3+16#64),[],[],load (s.readReg64 .x5),[]] := by
  rw [← gate_effect s d w]
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at d w
  simp (config := {decide := true}) [gate,observations,load,runDecoded,decodedEvents,
    instructionObservation,dataAccesses,Arm64.execInstWithSvc,Arm64.execAddSubImm,
    Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg,Arm64.MemWidth.bytes,Arm64.execAddSubShift,Arm64.evalAddSub,
    Arm64.shiftVal,Arm64.shift64,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,
    State.advancePC,State.setPState,State.setPC,d,w]
  split <;> rfl

#print axioms gate_checked
#print axioms gate_effect
#print axioms gate_events

end Crypto.BlsFastAggregateVerifyCached.ARM64
