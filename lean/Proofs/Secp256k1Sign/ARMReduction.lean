import Proofs.Secp256k1Sign.Reduction
import Proofs.Secp256k1Sign.ARMInput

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

def subtractOrder : List Instr :=
  [.addSubShift .W64 .SUBS .x13 .x9 .x13 .LSL 0,
   .addSubCarry .W64 .SUBS .x14 .x10 .x14,
   .addSubCarry .W64 .SUBS .x15 .x11 .x15,
   .addSubCarry .W64 .SUBS .x16 .x12 .x16]

def chooseReduced : List Instr :=
  [.condSelect .W64 .CSEL .x9 .x13 .x9 .CS,
   .condSelect .W64 .CSEL .x10 .x14 .x10 .CS,
   .condSelect .W64 .CSEL .x11 .x15 .x11 .CS,
   .condSelect .W64 .CSEL .x12 .x16 .x12 .CS]

def reduction := (loadOrder ++ subtractOrder) ++ chooseReduced

theorem reduction_bytes (os) : span os 40 10 = reduction ∧ span os 230 10 = reduction := by
  cases os <;> decide +kernel

private theorem difference (a b : Word) (c : Bool) :
    (AddWithCarry64 a (~~~b) c).1 = (subWord a b (!c)).1 := by
  simpa only [Bool.not_not] using (subtract_with_borrow a b (!c)).1

private theorem carry (a b : Word) (c : Bool) :
    (AddWithCarry64 a (~~~b) c).2.c = !(subWord a b (!c)).2 := by
  simpa only [Bool.not_not] using (subtract_with_borrow a b (!c)).2

structure Kept (n : Nat) (s t : State) : Prop where
  memory : t.mem = s.mem
  stack : t.sp = s.sp
  live : t.status = s.status
  pc : t.pc = s.pc + BitVec.ofNat 64 n
  saved : ∀ i : BitVec 5, 18#5 ≤ i → i < 31#5 → t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

private theorem load_order (s : State) (h : Ready s) :
    let t := runDecoded loadOrder s
    modulusLimbs t = orderWords ∧ limbs t = limbs s ∧ Kept 8 s t := by
  have a := h.readable 0
  have b := h.readable 1
  have c := h.readable 2
  have d := h.readable 3
  rw [← h.table]
  simp (config := {decide := true}) [loadAt, loadOrder, readLimbs, runDecoded, execInstWithSvc,
    execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized,
    State.writeReg, State.writeReg64, State.readReg64, State.advancePC,
    RegFile.read, RegFile.write, BitVec.add_assoc] at a b c d ⊢
  simp [a,b,c,d,BitVec.add_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rfl
  all_goals try simp (config := {decide := true}) [State.readReg64, RegFile.read]
  intro i lo hi
  have h13 : i ≠ 13#5 := by bv_omega
  have h14 : i ≠ 14#5 := by bv_omega
  have h15 : i ≠ 15#5 := by bv_omega
  have h16 : i ≠ 16#5 := by bv_omega
  simp [h13, h14, h15, h16]

private theorem subtract_effect (s : State) :
    let t := runDecoded subtractOrder s
    modulusLimbs t = (subLimbs (limbs s) (modulusLimbs s)).1 ∧
    t.pstate.c = !(subLimbs (limbs s) (modulusLimbs s)).2 ∧ limbs t = limbs s ∧ Kept 16 s t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rfl
  all_goals try
    intro i lo hi
    have h13 : i ≠ 13#5 := by bv_omega
    have h14 : i ≠ 14#5 := by bv_omega
    have h15 : i ≠ 15#5 := by bv_omega
    have h16 : i ≠ 16#5 := by bv_omega
    simp [subtractOrder, runDecoded, execInstWithSvc, execAddSubCarry, execAddSubShift, evalAddSub,
      State.writeReg, State.writeReg64, State.readReg64, State.setPState, State.advancePC,
      RegFile.read, RegFile.write, Reg.x13, Reg.x14, Reg.x15, Reg.x16,
      h13,h14,h15,h16]
  all_goals simp (config := {decide := true})
    [subtractOrder, runDecoded, execInstWithSvc, execAddSubCarry, execAddSubShift, evalAddSub, shiftVal,
      shift64, State.readReg, State.writeReg, limbs, modulusLimbs, subLimbs, carry, difference,
      State.readReg64, State.writeReg64, RegFile.read, RegFile.write, State.setPState,
      State.advancePC, BitVec.add_assoc]

private theorem select_effect (s : State) :
    let t := runDecoded chooseReduced s
    limbs t = (if s.pstate.c then modulusLimbs s else limbs s) ∧ Kept 16 s t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases bit : s.pstate.c <;> simp (config := {decide := true})
      [chooseReduced, runDecoded, limbs, modulusLimbs, execInstWithSvc, execCondSelect, ConditionHolds,
       State.readReg, State.readReg64, State.writeReg, State.writeReg64, State.advancePC,
       RegFile.read, RegFile.write, bit]
  all_goals try rfl
  · simp [chooseReduced, runDecoded, execInstWithSvc, execCondSelect, State.writeReg, State.writeReg64,
      State.advancePC, BitVec.add_assoc]
  · intro i lo hi
    have h9 : i ≠ 9#5 := by bv_omega
    have h10 : i ≠ 10#5 := by bv_omega
    have h11 : i ≠ 11#5 := by bv_omega
    have h12 : i ≠ 12#5 := by bv_omega
    simp [chooseReduced, runDecoded, execInstWithSvc, execCondSelect, State.writeReg,
      State.writeReg64, State.readReg64, State.advancePC, RegFile.read, RegFile.write,
      Reg.x9, Reg.x10, Reg.x11, Reg.x12, h9,h10,h11,h12]

attribute [local irreducible] runDecoded

theorem reduction_effect (s : State) (h : Ready s) :
    let t := runDecoded reduction s
    limbs t = reduceOrder (limbs s) ∧ Kept 40 s t := by
  rw [reduction, run_append, run_append]
  let a := runDecoded loadOrder s
  let b := runDecoded subtractOrder a
  obtain ⟨n,x,ka⟩ := load_order s h
  obtain ⟨diff,borrow,y,kb⟩ := subtract_effect a
  obtain ⟨result,kc⟩ := select_effect b
  refine ⟨result.trans ?_, kc.memory.trans (kb.memory.trans ka.memory),
    kc.stack.trans (kb.stack.trans ka.stack), kc.live.trans (kb.live.trans ka.live), ?_, ?_⟩
  · unfold b
    rw [borrow,diff,y]
    unfold a
    rw [n,x]
    cases flag : (subLimbs (limbs s) orderWords).2 <;> simp [reduceOrder,flag]
  · rw [kc.pc]
    unfold b
    rw [kb.pc]
    unfold a
    rw [ka.pc]
    simp [BitVec.add_assoc]
  · intro i lo hi
    exact (kc.saved i lo hi).trans ((kb.saved i lo hi).trans (ka.saved i lo hi))

theorem reduction_public {s t : State} (same : PublicRegisters [26] s t) (a : Ready s) (b : Ready t) :
    decodedEvents reduction s = decodedEvents reduction t := by
  let plan := fixedRegisters [26] loadOrder
  have shape : operations plan = loadOrder := by rfl
  have ok : checkedFlow [26] plan = true := by decide +kernel
  have noFlags : needsFlags (operations plan) = false := by rfl
  have x := (load_order s a).2.2.live.trans a.live
  have y := (load_order t b).2.2.live.trans b.live
  have both := paired_flow plan same (by simp [noFlags]) ok (shape.symm ▸ x) (shape.symm ▸ y)
  rw [shape] at both
  have tail (u v : State) (pc : u.pc = v.pc) (sp : u.sp = v.sp) :
      decodedEvents (subtractOrder ++ chooseReduced) u = decodedEvents (subtractOrder ++ chooseReduced) v := by
    simp (config := {decide := true}) [subtractOrder, chooseReduced, decodedEvents, instructionObservation,
      dataAccesses, execInstWithSvc, execAddSubShift, execAddSubCarry, evalAddSub, shiftVal,
      shift64, State.readReg, State.writeReg, State.writeReg64, State.setPState, State.advancePC,
      BitVec.add_assoc, pc, sp, execCondSelect]
  rw [reduction, List.append_assoc, decodedEvents_append _ _ s, decodedEvents_append _ _ t,
    both.1, tail _ _ both.2.pc both.2.stack]

theorem decoded_hash (os) (s : State) (h : Ready s) (hash : Reads s.mem (s.readReg64 .x20)) :
    (limbs (runDecoded (span os 34 6 ++ span os 40 10) s)).value =
      digestValue (digestAt s.mem (s.readReg64 .x20)) % order := by
  have r : Ready (loaded .hash s) := by
    constructor
    · exact h.live
    · rw [loaded_order]; exact h.readable
    · rw [loaded_order]; exact h.table
  rw [hash_bytes, (reduction_bytes os).1, run_append, load_effect .hash s hash,
    (reduction_effect _ r).1, reduceOrder_value, loaded_limbs, digest_words_value]
  rfl

end Crypto.Secp256k1.Sign.ARM64
