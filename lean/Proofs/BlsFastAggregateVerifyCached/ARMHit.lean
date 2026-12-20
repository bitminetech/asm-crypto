import Proofs.BlsFastAggregateVerifyCached.ARMStatusReplay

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



def hitGate (delta : BitVec 64) : List Instr :=
  [.ldr .W64 .X64 false .x9 (.Offset .x28 0),.addSubImm .W64 .SUBS .xzr .x9 2 false,
   .bCond .EQ delta]

theorem hit_checked : checkStraightLine (routineImage arm64Instructions) 392 (hitGate 264) = true ∧
    checkStraightLine (routineImage arm64Instructions) 524 (hitGate 132) = true := by
  decide +kernel

def onHit (delta : BitVec 64) (s : State) :=
  ((s.writeReg64 .x9 (tag s)).setPState
    (Arm64.AddWithCarry64 (tag s) (~~~2#64) true).2).setPC
    (if tag s = 2#64 then s.pc + 8#64 + delta else s.pc + 12#64)

theorem zero_sub_two (v : BitVec 64) :
    (Arm64.AddWithCarry64 v (~~~2#64) true).2.z = (v == 2#64) := by
  change ((Arm64.AddWithCarry64 v (~~~2#64) true).1 == 0#64) = _
  rw [addWithCarry64_sub]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,beq_iff_eq]
  bv_omega

theorem hit_effect (s : State) (delta : BitVec 64)
    (r : s.mem.canRead (s.readReg64 .x28) 8 = true) :
    runDecoded (hitGate delta) s = onHit delta s := by
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r
  simp (config := {decide := true}) [hitGate,onHit,tag,runDecoded,
    Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.execAddSubImm,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,Arm64.RegFile.read,
    Arm64.RegFile.write,State.advancePC,State.setPC,State.setPState,Memory.readSized,
    Arm64.ConditionHolds,BitVec.add_assoc,r]
  rw [show 18446744073709551613#64 = ~~~2#64 by decide,zero_sub_two]
  simp only [beq_iff_eq]
  split <;> rfl

def hitEvents (s : State) (delta : BitVec 64) :=
  observations s.pc s.sp (onHit delta s).pc [load (s.readReg64 .x28),[]]

theorem hit_events (s : State) (delta : BitVec 64)
    (r : s.mem.canRead (s.readReg64 .x28) 8 = true) :
    decodedEvents (hitGate delta) s = hitEvents s delta := by
  rw [hitEvents,← hit_effect _ _ r]
  simp (config := {decide := true}) [State.readReg64,Arm64.RegFile.read] at r
  simp (config := {decide := true}) [hitGate,observations,load,decodedEvents,runDecoded,
    instructionObservation,dataAccesses,Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.MemWidth.bytes,
    Arm64.execAddSubImm,Arm64.evalAddSub,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
    Arm64.RegFile.read,Arm64.RegFile.write,State.advancePC,State.setPC,State.setPState,Memory.readSized,r]
  all_goals split <;> rfl

#print axioms hit_checked
#print axioms zero_sub_two
#print axioms hit_effect
#print axioms hit_events

end Crypto.BlsFastAggregateVerifyCached.ARM64
