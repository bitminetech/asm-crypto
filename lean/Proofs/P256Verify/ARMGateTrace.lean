import Proofs.P256Verify.ARMGateAccess

namespace Crypto.P256.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Sign.ARM64 (combine loadOrder load_order)
open Crypto.P256.PointLoad.ARM64 (compareModulus compare_effect)
open ECDH.ARM64 (Reads)
open Crypto.Poly1305.ARM64 (addImm)

theorem resetFlag_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents resetFlag s = decodedEvents resetFlag t := by
  simp (config := {decide := true}) [resetFlag,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execMoveWide,

    State.writeReg,State.writeReg64,State.advancePC,
    RegFile.write,pc,sp]

theorem zeroGate_public (first : Bool) {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (next : (runDecoded (zeroGate first) s).pc = (runDecoded (zeroGate first) t).pc) :
    decodedEvents (zeroGate first) s = decodedEvents (zeroGate first) t := by
  have shape (u : State) :
      decodedEvents (zeroGate first) u = decodedEvents combine u ++
        [⟨u.pc + 12#64,(runDecoded (zeroGate first) u).pc,u.sp,u.sp,[]⟩] := by
    have proj : (runDecoded combine u).pc = u.pc + 12#64 ∧ (runDecoded combine u).sp = u.sp := by
      simp [combine,runDecoded,execInstWithSvc,execLogicalShift,evalLogical,State.advancePC,State.writeReg,State.writeReg64,BitVec.add_assoc]
    rw [zeroGate,decodedEvents_append,run_append,← proj.1,← proj.2]
    generalize runDecoded combine u = v
    simp [decodedEvents,instructionObservation,dataAccesses,runDecoded,execInstWithSvc,State.advancePC,State.setPC]
    all_goals split <;> rfl
  rw [shape s,shape t,next,pc,sp]
  simp (config := {decide := true}) [combine,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execLogicalShift,evalLogical,

    State.writeReg,State.readReg,State.writeReg64,State.readReg64,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc,pc,sp]

theorem boundR_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (pool : s.readReg64 .x26 = t.readReg64 .x26) (hs : Sign.ARM64.Ready s) (ht : Sign.ARM64.Ready t)
    (next : (runDecoded boundR s).pc = (runDecoded boundR t).pc) :
    decodedEvents boundR s = decodedEvents boundR t := by
  have shape (u : State) (h : Sign.ARM64.Ready u) :
      decodedEvents boundR u = decodedEvents (loadOrder ++ compareModulus) u ++
        [⟨u.pc + 24#64,(runDecoded boundR u).pc,u.sp,u.sp,[]⟩] := by
    have proj : (runDecoded (loadOrder ++ compareModulus) u).pc = u.pc + 24#64 ∧ (runDecoded (loadOrder ++ compareModulus) u).sp = u.sp := by
      have z := (load_order u h).2.2
      have c := Crypto.P256.PointLoad.ARM64.compare_effect (runDecoded loadOrder u)
      rw [run_append,c.pc,c.stack,z.stack,z.pc,BitVec.add_assoc]
      exact ⟨rfl,rfl⟩
    rw [boundR,decodedEvents_append,run_append (loadOrder ++ compareModulus) _ u,← proj.1,← proj.2]
    generalize runDecoded (loadOrder ++ compareModulus) u = v
    simp [decodedEvents,instructionObservation,dataAccesses,runDecoded,execInstWithSvc,State.advancePC,State.setPC]
    all_goals split <;> rfl
  rw [shape s hs,shape t ht,next,pc,sp]
  have a := hs.readable 0
  have b := hs.readable 1
  have c := hs.readable 2
  have d := hs.readable 3
  have e := ht.readable 0
  have f := ht.readable 1
  have g := ht.readable 2
  have h := ht.readable 3
  change s.regs.regs 26#5 = t.regs.regs 26#5 at pool
  simp (config := {decide := true}) [Sign.ARM64.loadAt,State.readReg64,RegFile.read,pool] at a b c d e f g h
  simp (config := {decide := true}) [loadOrder,compareModulus,pool,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubShift,execAddSubCarry,evalAddSub,execLdp,
    checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,Memory.readSized,
    State.writeReg,State.readReg,State.writeReg64,State.readReg64,State.setPState,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc,pc,sp,a,b,c,d,e,f,g,h]

theorem boundS_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (pool : s.readReg64 .x26 = t.readReg64 .x26) (hs : Sign.ARM64.Ready s) (ht : Sign.ARM64.Ready t)
    (next : (runDecoded boundS s).pc = (runDecoded boundS t).pc) :
    decodedEvents boundS s = decodedEvents boundS t := by
  have shape (u : State) (h : Sign.ARM64.Ready u) :
      decodedEvents boundS u = decodedEvents (loadOrder ++ compareModulus) u ++
        [⟨u.pc + 24#64,(runDecoded boundS u).pc,u.sp,u.sp,[]⟩] := by
    have proj : (runDecoded (loadOrder ++ compareModulus) u).pc = u.pc + 24#64 ∧ (runDecoded (loadOrder ++ compareModulus) u).sp = u.sp := by
      have z := (load_order u h).2.2
      have c := Crypto.P256.PointLoad.ARM64.compare_effect (runDecoded loadOrder u)
      rw [run_append,c.pc,c.stack,z.stack,z.pc,BitVec.add_assoc]
      exact ⟨rfl,rfl⟩
    rw [boundS,decodedEvents_append,run_append (loadOrder ++ compareModulus) _ u,← proj.1,← proj.2]
    generalize runDecoded (loadOrder ++ compareModulus) u = v
    simp [decodedEvents,instructionObservation,dataAccesses,runDecoded,execInstWithSvc,State.advancePC,State.setPC]
    all_goals split <;> rfl
  rw [shape s hs,shape t ht,next,pc,sp]
  have a := hs.readable 0
  have b := hs.readable 1
  have c := hs.readable 2
  have d := hs.readable 3
  have e := ht.readable 0
  have f := ht.readable 1
  have g := ht.readable 2
  have h := ht.readable 3
  change s.regs.regs 26#5 = t.regs.regs 26#5 at pool
  simp (config := {decide := true}) [Sign.ARM64.loadAt,State.readReg64,RegFile.read,pool] at a b c d e f g h
  simp (config := {decide := true}) [loadOrder,compareModulus,pool,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubShift,execAddSubCarry,evalAddSub,execLdp,
    checkAddrSPAligned,AddrMode.baseReg,checkRegSPAligned,evalAddrMode,Memory.readSized,
    State.writeReg,State.readReg,State.writeReg64,State.readReg64,State.setPState,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc,pc,sp,a,b,c,d,e,f,g,h]

theorem advanceSig_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents advanceSig s = decodedEvents advanceSig t := by
  simp (config := {decide := true}) [advanceSig,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,evalAddSub,

    State.writeReg,State.readReg,State.writeReg64,State.readReg64,State.advancePC,
    RegFile.read,RegFile.write,addImm,execAddSubImm,pc,sp]

end Crypto.P256.Verify.ARM64
