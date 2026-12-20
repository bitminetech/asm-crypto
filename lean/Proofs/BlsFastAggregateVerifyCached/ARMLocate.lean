import Proofs.BlsFastAggregateVerifyCached.ARMHints

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Crypto.BlsFastAggregateVerifyCached.Image
open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)


def addresses : List Instr := [
  .ldr .W64 .X64 false .x10 (.Offset .x21 8), .dataProc3 .W64 .MADD .x27 .x9 .x10 .x19,
  .ldr .W64 .X64 false .x10 (.Offset .x21 16), .addSubShift .W64 .ADD .x10 .x21 .x10 .LSL 0,
  .moveWide .W64 .MOVZ .x11 152 0, .dataProc3 .W64 .MADD .x28 .x9 .x11 .x10]

theorem address_checked : checkStraightLine (routineImage arm64Instructions) 268 addresses = true := by
  decide +kernel

def stride (s : State) := s.mem.read64 (s.readReg64 .x21 + 8#64)
def slots (s : State) := s.readReg64 .x21 + s.mem.read64 (s.readReg64 .x21 + 16#64)
def inputAt (s : State) (i : BitVec 64) := s.readReg64 .x19 + i * stride s
def slotAt (s : State) (i : BitVec 64) := slots s + i * 152#64

def keyState (s : State) :=
  ((s.writeReg64 .x12 (stride s)).writeReg64 .x13 (inputAt s (s.readReg64 .x11))).setPC
    (s.pc + 8#64)

def slotState (s : State) :=
  ((s.writeReg64 .x12 (slots s)).writeReg64 .x13 (slotAt s (s.readReg64 .x11))).setPC
    (s.pc + 16#64)

def located (s : State) :=
  let a := (s.writeReg64 .x27 (inputAt s (s.readReg64 .x9))).writeReg64 .x10 (slots s)
  ((a.writeReg64 .x11 152).writeReg64 .x28 (slotAt s (s.readReg64 .x9))).setPC
    (s.pc + 24#64)

theorem key_effect (s : State) (r8 : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true) :
    runDecoded hintKey s = keyState s := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r8
  simp (config := {decide := true}) [hintKey,keyState,stride,inputAt,runDecoded,Arm64.execInstWithSvc,
    Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPC,Memory.readSized,
    Arm64.execDataProc3,BitVec.add_assoc,r8]

theorem key_events (s : State) (r8 : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true) :
    decodedEvents hintKey s = observations s.pc s.sp (keyState s).pc [load (s.readReg64 .x21+8#64)] := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r8
  simp (config := {decide := true}) [hintKey,keyState,stride,inputAt,Arm64.execInstWithSvc,
    decodedEvents,observations,load,instructionObservation,dataAccesses,Arm64.MemWidth.bytes,
    Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPC,Memory.readSized,
    Arm64.execDataProc3,BitVec.add_assoc,r8]

theorem slot_effect (s : State) (r16 : s.mem.canRead (s.readReg64 .x21 + 16#64) 8 = true) :
    runDecoded hintSlot s = slotState s := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r16
  simp (config := {decide := true}) [hintSlot,slotState,slots,slotAt,runDecoded,Arm64.execInstWithSvc,
    Arm64.execAddSubShift,Arm64.evalAddSub,Arm64.shiftVal,Arm64.shift64,Arm64.execMoveWide,
    Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPC,Memory.readSized,
    Arm64.execDataProc3,addWithCarry64_add,BitVec.add_assoc,r16]
  funext j
  split_ifs <;> rfl

theorem slot_events (s : State) (r16 : s.mem.canRead (s.readReg64 .x21 + 16#64) 8 = true) :
    decodedEvents hintSlot s = observations s.pc s.sp (slotState s).pc [load (s.readReg64 .x21+16#64),[],[]] := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r16
  simp (config := {decide := true}) [hintSlot,slotState,slots,slotAt,Arm64.execInstWithSvc,
    decodedEvents,observations,load,instructionObservation,dataAccesses,Arm64.MemWidth.bytes,
    Arm64.execAddSubShift,Arm64.evalAddSub,Arm64.shiftVal,Arm64.shift64,Arm64.execMoveWide,
    Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPC,Memory.readSized,
    Arm64.execDataProc3,addWithCarry64_add,BitVec.add_assoc,r16]

theorem address_effect (s : State) (r8 : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true) (r16 : s.mem.canRead (s.readReg64 .x21 + 16#64) 8 = true) :
    runDecoded addresses s = located s := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r8 r16
  simp (config := {decide := true}) [addresses,inputAt,slotAt,slots,stride,located,runDecoded,Arm64.execInstWithSvc,
    Arm64.execAddSubShift,Arm64.evalAddSub,Arm64.shiftVal,Arm64.shift64,Arm64.execMoveWide,
    Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPC,Memory.readSized,
    Arm64.execDataProc3,addWithCarry64_add,BitVec.add_assoc,r8,r16]
  funext j
  split_ifs <;> rfl

theorem address_events (s : State) (r8 : s.mem.canRead (s.readReg64 .x21 + 8#64) 8 = true) (r16 : s.mem.canRead (s.readReg64 .x21 + 16#64) 8 = true) :
    decodedEvents addresses s = observations s.pc s.sp (located s).pc [load (s.readReg64 .x21+8#64),[],load (s.readReg64 .x21+16#64),[],[]] := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r8 r16
  simp (config := {decide := true}) [addresses,inputAt,slotAt,slots,stride,located,Arm64.execInstWithSvc,
    decodedEvents,observations,load,instructionObservation,dataAccesses,Arm64.MemWidth.bytes,
    Arm64.execAddSubShift,Arm64.evalAddSub,Arm64.shiftVal,Arm64.shift64,Arm64.execMoveWide,
    Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPC,Memory.readSized,
    Arm64.execDataProc3,addWithCarry64_add,BitVec.add_assoc,r8,r16]

#print axioms address_checked
#print axioms key_effect
#print axioms key_events
#print axioms slot_effect
#print axioms slot_events
#print axioms address_effect
#print axioms address_events

end Crypto.BlsFastAggregateVerifyCached.ARM64
