import Proofs.Secp256k1Sign.ARMExit

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation InstructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.ModPow.ARM64 (fixedRegisters paired_flow operations checkedFlow)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.P256.PointLoad.ARM64 (compareModulus compare_effect)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open ECDH.ARM64 (run_append Reads)

set_option maxRecDepth 22000
set_option maxHeartbeats 3300000

theorem exhaustion_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (full : s.readReg64 .x23 = t.readReg64 .x23) :
    decodedEvents exhaustion s = decodedEvents exhaustion t := by
  change s.regs.regs 23#5 = t.regs.regs 23#5 at full
  simp (config := {decide := true}) [exhaustion,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execMoveWide,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,State.setPC,RegFile.read,RegFile.write,pc,sp,full]
  all_goals split <;> exact ⟨rfl,rfl⟩

theorem fetch_public (off : BitVec 12) {s t : State} (same : PublicRegisters [26] s t)
    (vs : s.status = .Running) (vt : t.status = .Running)
    (rs : Reads s.mem (s.sp + off.setWidth 64)) (rt : Reads t.mem (t.sp + off.setWidth 64)) :
    decodedEvents (fetchWords off) s = decodedEvents (fetchWords off) t ∧
    PublicRegisters [26,15] (runDecoded (fetchWords off) s) (runDecoded (fetchWords off) t) := by
  let plan := fixedRegisters [26,15] (fetchWords off)
  have shape : operations plan = fetchWords off := by rfl
  have ok : checkedFlow [26] plan = true := by rfl
  have noFlags : needsFlags (operations plan) = false := by rfl
  have ls := (fetch_effect s off rs).2.live.trans vs
  have lt := (fetch_effect t off rt).2.live.trans vt
  exact paired_flow plan same (by simp [noFlags]) ok (shape.symm ▸ ls) (shape.symm ▸ lt)

private theorem overflow_events (s : State) :
    decodedEvents overflow s =
      [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,
       ⟨s.pc+4#64,(runDecoded overflow s).pc,s.sp,s.sp,[]⟩] := by
  have sp : (runDecoded overflow s).sp = s.sp := by rw [overflow_effect]; rfl
  change ([⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩,
    ⟨s.pc+4#64,(runDecoded overflow s).pc,s.sp,(runDecoded overflow s).sp,[]⟩] :
      List InstructionObservation) = _
  rw [sp]

private theorem compare_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents compareModulus s = decodedEvents compareModulus t := by
  simp (config := {decide := true}) [compareModulus,decodedEvents,instructionObservation,dataAccesses,
    execInstWithSvc,execAddSubShift,execAddSubCarry,evalAddSub,shiftVal,shift64,State.readReg,
    State.writeReg,State.writeReg64,State.setPState,State.advancePC,BitVec.add_assoc,pc,sp]

attribute [local irreducible] runDecoded decodedEvents

theorem recovery_public {s t : State} (same : PublicRegisters [26] s t) (a : Ready s) (b : Ready t)
    (rs : Reads s.mem (s.sp + 128#64)) (rt : Reads t.mem (t.sp + 128#64))
    (ok : (readLimbs s.mem (s.sp + 128#64)).value < order ↔
      (readLimbs t.mem (t.sp + 128#64)).value < order) :
    decodedEvents recovery s = decodedEvents recovery t ∧ (runDecoded recovery s).pc = (runDecoded recovery t).pc := by
  have endPC : (runDecoded recovery s).pc = (runDecoded recovery t).pc := by
    rw [(recovery_effect s a rs).pc,(recovery_effect t b rt).pc]
    simp only [same.pc,ok]
  refine ⟨?_,endPC⟩
  have f := fetch_public 128 same a.live b.live rs rt
  have live {u : State} (h : Ready u) (r : Reads u.mem (u.sp + 128#64)) :
      (runDecoded loadOrder (runDecoded (fetchWords 128) u)).status = .Running := by
    have l := (recovery_effect u h r).live.trans h.live
    rw [recovery,run_append,run_append,run_append,overflow_effect] at l
    exact (compare_effect _).status.symm.trans l
  let plan := fixedRegisters [26] loadOrder
  have shape : operations plan = loadOrder := by rfl
  have check : checkedFlow [26,15] plan = true := by decide +kernel
  have noFlags : needsFlags (operations plan) = false := by rfl
  have pair := paired_flow plan f.2 (by simp [noFlags]) check (shape.symm ▸ live a rs) (shape.symm ▸ live b rt)
  rw [shape] at pair
  rw [recovery,run_append,run_append,run_append,run_append,run_append,run_append] at endPC
  simp only [recovery,decodedEvents_append,run_append,f.1,pair.1,compare_public pair.2.pc pair.2.stack,
    overflow_events,endPC,(compare_effect _).pc,(compare_effect _).stack,pair.2.pc,pair.2.stack]

end Crypto.Secp256k1.Sign.ARM64
