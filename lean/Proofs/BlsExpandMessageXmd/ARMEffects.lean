import Proofs.BlsExpandMessageXmd.ARMGate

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

private theorem above_limit (n : Word) :
    Arm64.ConditionHolds .HI (Arm64.AddWithCarry64 n 18446744073709543455#64 true).2 =
      decide (8160 < n.toNat) := higher n 8160#64

theorem length_effect (s : State) (p : s.mem.canRead (s.readReg64 .x2) 8 = true) :
    runDecoded lengthGate s = afterLength s := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at p
  simp (config := {decide := true}) [lengthGate,afterLength,len,maxLength,Arm64.execMoveWide,runDecoded,
    Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Memory.readSized,p,
    Arm64.execAddSubShift,Arm64.shiftVal,Arm64.shift64,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPState,
    State.setPC,above_limit,BitVec.add_assoc]
  split <;> rfl

theorem counts_effect (s : State) (p : s.mem.canRead (s.readReg64 .x0+16#64) 8 = true)
    (q : s.mem.canRead (s.readReg64 .x1+16#64) 8 = true) :
    runDecoded countsGate s = afterCounts s := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at p q
  simp (config := {decide := true}) [countsGate,afterCounts,msg,dst,runDecoded,
    Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Memory.readSized,p,
    q,Arm64.execAddSubShift,Arm64.shiftVal,Arm64.shift64,
    addWithCarry64_add,Arm64.evalAddSub,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,
    State.advancePC,State.setPState,State.setPC,Arm64.ConditionHolds,overflow,
    BitVec.add_assoc]
  split <;> rfl

theorem fixed_effect (s : State) :
    runDecoded fixedGate s = afterFixed s := by
  simp (config := {decide := true}) [fixedGate,afterFixed,Arm64.execAddSubImm,runDecoded,
    Arm64.execInstWithSvc,addWithCarry64_add,Arm64.evalAddSub,State.readReg,
    State.writeReg,State.readReg64,State.writeReg64,Arm64.RegFile.read,
    Arm64.RegFile.write,State.advancePC,State.setPState,State.setPC,
    Arm64.ConditionHolds,overflow,BitVec.add_assoc]
  split <;> rfl

theorem scratch_effect (s : State) (p : s.mem.canRead (s.readReg64 .x3) 8 = true) :
    runDecoded scratchGate s = afterScratch s := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at p
  simp (config := {decide := true}) [scratchGate,afterScratch,work,runDecoded,
    Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Memory.readSized,p,
    Arm64.execAddSubShift,Arm64.shiftVal,Arm64.shift64,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPState,
    State.setPC,Arm64.ConditionHolds,carry64_sub_ge,BitVec.add_assoc]
  split <;> rfl

theorem output_effect (s : State) (p : s.mem.canRead (s.readReg64 .x4) 8 = true) :
    runDecoded outputGate s = afterOutput s := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at p
  simp (config := {decide := true}) [outputGate,afterOutput,outSize,Arm64.execAddSubImm,addWithCarry64_add,runDecoded,
    Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Memory.readSized,p,
    Arm64.execAddSubShift,Arm64.shiftVal,Arm64.shift64,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPState,
    State.setPC,Arm64.ConditionHolds,carry64_sub_ge,BitVec.add_assoc]
  split <;> rfl

#print axioms length_effect
#print axioms counts_effect
#print axioms fixed_effect
#print axioms scratch_effect
#print axioms output_effect

end Crypto.BlsExpandMessageXmd.ARM64
