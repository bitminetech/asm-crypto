import Proofs.BlsFastAggregateVerifyCached.ARMGate

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.ARM64

open Crypto.BlsFastAggregateVerifyCached.Image
open Arm64 (Reg State Instr Memory)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

def guardCode : List Instr :=
  [.ldr .W64 .X64 false .x9 (.PostIndex .x20 8),
   .ldr .W64 .X64 false .x10 (.Offset .x21 24),
   .addSubShift .W64 .SUBS .xzr .x9 .x10 .LSL 0,
   .bCond .CS 468]

theorem guard_checked : checkStraightLine (routineImage arm64Instructions) 184 guardCode = true := by
  decide +kernel

def indexWord (s : State) := s.mem.read64 (s.readReg64 .x20)
def limitWord (s : State) := s.mem.read64 (s.readReg64 .x21 + 24#64)
def guarded (s : State) :=
  let a := (s.writeReg64 .x20 (s.readReg64 .x20 + 8#64)).writeReg64 .x9 (indexWord s)
  let b := (a.writeReg64 .x10 (limitWord s)).setPState
    (Arm64.AddWithCarry64 (indexWord s) (~~~(limitWord s)) true).2
  b.setPC (s.pc + if (indexWord s).toNat < (limitWord s).toNat then 16#64 else 480#64)

structure GuardAccess (s : State) : Prop where
  index : s.mem.canRead (s.readReg64 .x20) 8 = true
  limit : s.mem.canRead (s.readReg64 .x21+24#64) 8 = true

theorem guard_effect (s : State) (h : GuardAccess s) : runDecoded guardCode s = guarded s := by
  obtain ⟨d,w⟩ := h
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at d w
  simp (config := {decide := true}) [guardCode,guarded,indexWord,limitWord,runDecoded,
    Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Memory.readSized,d,w,
    Arm64.execAddSubShift,Arm64.shiftVal,Arm64.shift64,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPState,
    State.setPC,Arm64.ConditionHolds,carry64_sub_ge,BitVec.add_assoc]
  all_goals split <;> simp_all

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsExpandMessageXmd.ARM64 (observations load)

def guardEvents (s : State) := observations s.pc s.sp (guarded s).pc
  [load (s.readReg64 .x20),load (s.readReg64 .x21+24#64),[]]

theorem guard_events (s : State) (h : GuardAccess s) :
    decodedEvents guardCode s = guardEvents s := by
  unfold guardEvents
  rw [← guard_effect s h]
  obtain ⟨d,w⟩ := h
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at d w
  simp (config := {decide := true}) [guardCode,observations,load,runDecoded,decodedEvents,
    instructionObservation,dataAccesses,Arm64.execInstWithSvc,
    Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg,Arm64.MemWidth.bytes,Arm64.execAddSubShift,Arm64.evalAddSub,
    Arm64.shiftVal,Arm64.shift64,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,
    State.advancePC,State.setPState,State.setPC,d,w]
  all_goals split <;> rfl

#print axioms guard_checked
#print axioms guard_effect
#print axioms guard_events

end Crypto.BlsFastAggregateVerifyCached.ARM64
