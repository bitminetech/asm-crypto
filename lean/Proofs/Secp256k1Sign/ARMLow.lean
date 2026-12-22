import Proofs.Secp256k1Sign.ARMExitTrace

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.P256.ModAdd (Word Words subWord subLimbs)
open Crypto.P256.ModAdd.ARM64 (subtract_with_borrow readLimbs)
open Crypto.P256.PointLoad.ARM64 (limbs modulusLimbs)
open Crypto.Secp256k1.PublicKey (order orderWords)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.ModPow.ARM64 (fixedRegisters paired_flow operations checkedFlow)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open ECDH.ARM64 (run_append Reads)

set_option maxRecDepth 22000
set_option maxHeartbeats 4600000

def negateScalar : List Instr :=
  [.addSubShift .W64 .SUBS .x13 .x13 .x9 .LSL 0,
   .addSubCarry .W64 .SUBS .x14 .x14 .x10,
   .addSubCarry .W64 .SUBS .x15 .x15 .x11,
   .addSubCarry .W64 .SUB .x16 .x16 .x12]

def compareScalar : List Instr :=
  [.addSubShift .W64 .SUBS .xzr .x13 .x9 .LSL 0,
   .addSubCarry .W64 .SUBS .xzr .x14 .x10,
   .addSubCarry .W64 .SUBS .xzr .x15 .x11,
   .addSubCarry .W64 .SUBS .xzr .x16 .x12]

def chooseLow : List Instr :=
  [.condSelect .W64 .CSEL .x9 .x13 .x9 .CC,
   .condSelect .W64 .CSEL .x10 .x14 .x10 .CC,
   .condSelect .W64 .CSEL .x11 .x15 .x11 .CC,
   .condSelect .W64 .CSEL .x12 .x16 .x12 .CC]


def normalize := ((loadOrder ++ negateScalar) ++ compareScalar) ++ chooseLow

theorem low_bytes (os) : span os 340 14 = normalize := by cases os <;> decide +kernel

private theorem negated (a b : Word) (c : Bool) :
    (AddWithCarry64 a (~~~b) c).1 = (subWord a b (!c)).1 := by
  simpa only [Bool.not_not] using (subtract_with_borrow a b (!c)).1

private theorem subCarry (a b : Word) (c : Bool) :
    (AddWithCarry64 a (~~~b) c).2.c = !(subWord a b (!c)).2 := by
  simpa only [Bool.not_not] using (subtract_with_borrow a b (!c)).2

private theorem negate_effect (s : State) :
    let t := runDecoded negateScalar s
    modulusLimbs t = (subLimbs (modulusLimbs s) (limbs s)).1 ∧
    limbs t = limbs s ∧ Kept 16 s t := by
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_, ?_⟩
  all_goals try
    intro i lo hi
    have h13 : i ≠ 13#5 := by bv_omega
    have h14 : i ≠ 14#5 := by bv_omega
    have h15 : i ≠ 15#5 := by bv_omega
    have h16 : i ≠ 16#5 := by bv_omega
    simp [negateScalar, runDecoded, execInstWithSvc, execAddSubCarry, execAddSubShift, evalAddSub,
      State.writeReg, State.writeReg64, State.readReg64, State.setPState, State.advancePC,
      RegFile.read, RegFile.write, Reg.x13, Reg.x14, Reg.x15, Reg.x16,
      h13,h14,h15,h16]
  all_goals simp (config := {decide := true})
    [negateScalar, runDecoded, execInstWithSvc, execAddSubCarry, execAddSubShift, evalAddSub, shiftVal,
      shift64, State.readReg, State.writeReg, limbs, modulusLimbs, subLimbs, subCarry, negated,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPState,
      State.advancePC, BitVec.add_assoc]

private theorem choose_low (s : State) :
    let t := runDecoded chooseLow s
    limbs t = (if s.pstate.c then limbs s else modulusLimbs s) ∧ Kept 16 s t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases bit : s.pstate.c <;> simp (config := {decide := true})
      [chooseLow, runDecoded, limbs, modulusLimbs, execInstWithSvc, execCondSelect, ConditionHolds,
       State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
       RegFile.read, RegFile.write, bit]
  all_goals try rfl
  · simp [chooseLow, runDecoded, execInstWithSvc, execCondSelect, State.writeReg, State.writeReg64,
      State.advancePC, BitVec.add_assoc]
  · intro i lo hi
    have h9 : i ≠ 9#5 := by bv_omega
    have h10 : i ≠ 10#5 := by bv_omega
    have h11 : i ≠ 11#5 := by bv_omega
    have h12 : i ≠ 12#5 := by bv_omega
    simp [chooseLow, runDecoded, execInstWithSvc, execCondSelect, State.writeReg,
      State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write,
      Reg.x9, Reg.x10, Reg.x11, Reg.x12, h9,h10,h11,h12]

private theorem compare_scalar (s : State) :
    let t := runDecoded compareScalar s
    t.pstate.c = !(subLimbs (modulusLimbs s) (limbs s)).2 ∧
    t.regs = s.regs ∧ Kept 16 s t := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true})
    [compareScalar,runDecoded,execInstWithSvc,execAddSubShift,execAddSubCarry,evalAddSub,
     shiftVal,shift64,State.readReg,State.writeReg,limbs,modulusLimbs,subLimbs,subCarry,
     Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,Reg.x14,Reg.x15,Reg.x16,
     State.readReg64,RegFile.read,State.setPState,State.advancePC,BitVec.add_assoc]

attribute [local irreducible] runDecoded

theorem low_effect (s : State) (h : Ready s) :
    let t := runDecoded normalize s
    limbs t = lowWords (limbs s) ∧ Kept 56 s t := by
  let a := runDecoded loadOrder s
  let b := runDecoded negateScalar a
  let c := runDecoded compareScalar b
  obtain ⟨n,x,ka⟩ := load_order s h
  obtain ⟨d,y,kb⟩ := negate_effect a
  obtain ⟨flag,regs,kc⟩ := compare_scalar b
  obtain ⟨w,kt⟩ := choose_low c
  have wb : limbs b = limbs s := y.trans x
  have db : modulusLimbs b = complement (limbs s) := by
    unfold b; rw [d]; unfold a; rw [n,x]; rfl
  have wc : limbs c = limbs b := by simp only [c,limbs,State.readReg64,regs]
  have dc : modulusLimbs c = modulusLimbs b := by simp only [c,modulusLimbs,State.readReg64,regs]
  rw [normalize,run_append,run_append,run_append]
  refine ⟨w.trans ?_,kt.memory.trans (kc.memory.trans (kb.memory.trans ka.memory)),
    kt.stack.trans (kc.stack.trans (kb.stack.trans ka.stack)),
    kt.live.trans (kc.live.trans (kb.live.trans ka.live)),?_,?_⟩
  · rw [wc,dc]; unfold c; rw [flag,wb,db]
    cases val : (subLimbs (complement (limbs s)) (limbs s)).2 <;> simp [lowWords,val]
  · change (runDecoded chooseLow c).pc = _
    rw [kt.pc]; unfold c; rw [kc.pc]; unfold b; rw [kb.pc]; unfold a; rw [ka.pc]
    simp [BitVec.add_assoc]
  · intro i lo hi
    exact (kt.saved i lo hi).trans ((kc.saved i lo hi).trans ((kb.saved i lo hi).trans (ka.saved i lo hi)))

theorem low_public {s t : State} (same : PublicRegisters [26] s t) (a : Ready s) (b : Ready t) :
    decodedEvents normalize s = decodedEvents normalize t := by
  let plan := fixedRegisters [26] loadOrder
  have shape : operations plan = loadOrder := by rfl
  have ok : checkedFlow [26] plan = true := by decide +kernel
  have noFlags : needsFlags (operations plan) = false := by rfl
  have x := (load_order s a).2.2.live.trans a.live
  have y := (load_order t b).2.2.live.trans b.live
  have both := paired_flow plan same (by simp [noFlags]) ok (shape.symm ▸ x) (shape.symm ▸ y)
  rw [shape] at both
  have tail (u v : State) (pc : u.pc = v.pc) (sp : u.sp = v.sp) :
      decodedEvents (negateScalar ++ (compareScalar ++ chooseLow)) u =
      decodedEvents (negateScalar ++ (compareScalar ++ chooseLow)) v := by
    simp (config := {decide := true}) [negateScalar,compareScalar,chooseLow,decodedEvents,
      instructionObservation,dataAccesses,execInstWithSvc,execAddSubShift,execAddSubCarry,evalAddSub,
      shiftVal,shift64,State.readReg,State.writeReg,State.writeReg64,State.setPState,State.advancePC,
      BitVec.add_assoc,pc,sp,execCondSelect]
  simp only [normalize,List.append_assoc]
  rw [decodedEvents_append _ _ s,decodedEvents_append _ _ t,both.1,tail _ _ both.2.pc both.2.stack]

end Crypto.Secp256k1.Sign.ARM64
