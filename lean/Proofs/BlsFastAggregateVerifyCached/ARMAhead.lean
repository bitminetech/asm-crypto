import Proofs.BlsFastAggregateVerifyCached.ARMGuard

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

def checkLeft : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x26 1 false,.bCond .LS 64]

def checkNext : List Instr :=
  [.ldr .W64 .X64 false .x11 (.Offset .x20 0),
   .addSubShift .W64 .SUBS .xzr .x11 .x10 .LSL 0,.bCond .CS 52]

theorem left_checked : checkStraightLine (routineImage arm64Instructions) 200 checkLeft = true := by
  decide +kernel

theorem next_checked : checkStraightLine (routineImage arm64Instructions) 208 checkNext = true := by
  decide +kernel

def tested (s : State) :=
  (s.setPState (Arm64.AddWithCarry64 (s.readReg64 .x26) (~~~1#64) true).2).setPC
    (s.pc + if (s.readReg64 .x26).toNat ≤ 1 then 68#64 else 8#64)

theorem zero_sub_one (x : BitVec 64) :
    (Arm64.AddWithCarry64 x (~~~1#64) true).2.z = decide (x.toNat = 1) := by
  change ((Arm64.AddWithCarry64 x (~~~1#64) true).1 == 0#64) = _
  rw [addWithCarry64_sub]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    rw [BitVec.toNat_sub] at e
    have lt := x.isLt
    simp only [BitVec.toNat_ofNat,Nat.reducePow,Nat.reduceMod] at e lt
    omega
  · intro h
    rw [show x = 1#64 from BitVec.eq_of_toNat_eq h]
    rfl

theorem left_effect (s : State) : runDecoded checkLeft s = tested s := by
  simp (config := {decide := true}) [checkLeft,tested,runDecoded,Arm64.execInstWithSvc,
    Arm64.execAddSubImm,Arm64.evalAddSub,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,Arm64.RegFile.read,State.advancePC,State.setPState,
    State.setPC,Arm64.ConditionHolds,BitVec.add_assoc]
  rw [show 18446744073709551614#64 = ~~~1#64 by decide,carry64_sub_ge,zero_sub_one]
  simp only [decide_eq_false_iff_not,decide_eq_true_eq,BitVec.toNat_ofNat]
  split <;> split <;> first | rfl | omega


theorem left_events (s : State) :
    decodedEvents checkLeft s = observations s.pc s.sp (tested s).pc [[]] := by
  rw [← left_effect]
  simp (config := {decide := true}) [checkLeft,observations,runDecoded,decodedEvents,
    instructionObservation,dataAccesses,Arm64.execInstWithSvc,Arm64.execAddSubImm,
    Arm64.evalAddSub,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,State.advancePC,State.setPState,State.setPC]
  all_goals split <;> rfl

def peekWord (s : State) := s.mem.read64 (s.readReg64 .x20)

def peeked (s : State) :=
  ((s.writeReg64 .x11 (peekWord s)).setPState
    (Arm64.AddWithCarry64 (peekWord s) (~~~(s.readReg64 .x10)) true).2).setPC
    (s.pc + if (peekWord s).toNat < (s.readReg64 .x10).toNat then 12#64 else 60#64)

theorem next_effect (s : State) (r : s.mem.canRead (s.readReg64 .x20) 8 = true) :
    runDecoded checkNext s = peeked s := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r
  simp (config := {decide := true}) [checkNext,peeked,peekWord,runDecoded,
    Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Memory.readSized,r,
    Arm64.execAddSubShift,Arm64.shiftVal,Arm64.shift64,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPState,
    State.setPC,Arm64.ConditionHolds,carry64_sub_ge,BitVec.add_assoc]
  all_goals split <;> simp_all

theorem next_events (s : State) (r : s.mem.canRead (s.readReg64 .x20) 8 = true) :
    decodedEvents checkNext s = observations s.pc s.sp (peeked s).pc [load (s.readReg64 .x20),[]] := by
  rw [← next_effect s r]
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r
  simp (config := {decide := true}) [checkNext,observations,load,runDecoded,decodedEvents,
    instructionObservation,dataAccesses,Arm64.execInstWithSvc,
    Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg,Arm64.MemWidth.bytes,Arm64.execAddSubShift,Arm64.evalAddSub,
    Arm64.shiftVal,Arm64.shift64,State.readReg,State.writeReg,State.readReg64,
    State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPState,State.setPC,r]
  all_goals split <;> rfl

#print axioms left_checked
#print axioms next_checked
#print axioms zero_sub_one
#print axioms left_effect
#print axioms left_events
#print axioms next_effect
#print axioms next_events

end Crypto.BlsFastAggregateVerifyCached.ARM64
