import Proofs.Ed25519PublicKey.ARM64PointMulExecution
import Proofs.Ed25519PublicKey.ARM64PointLocalResult

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey (ExtendedPoint add double prefixPoint prefixPoint_next prefixPoint_complete)
open Crypto.Reference.SHA512Block (Word)

def accumulator (s : Arm64.State) : ExtendedPoint := (pointAt s s.sp).point

attribute [local irreducible] mulAdded mulDoubled mulAddEntry mulDoubleEntry pointOperands selectPrefix

structure MulRoundData (s : Arm64.State) (q : ExtendedPoint) : Prop where
  doubleSlots : PointSlots .doubling (pointOperands .doubling (mulDoubleEntry s))
  doubleLiteral : CoefficientReads .doubling (mulDoubleEntry s)
  doubleReturn : PointReturnRead .doubling (mulDoubleEntry s)
  doubleInput : (stackPoint (pointOperands .doubling (mulDoubleEntry s)) 0).point = accumulator s
  doubleOutput : (pointOperands .doubling (mulDoubleEntry s)).readReg64 .x19 = (mulAdded s).sp
  addSlots : PointSlots .addition (pointOperands .addition (mulAddEntry s))
  addLiteral : CoefficientReads .addition (mulAddEntry s)
  addReturn : PointReturnRead .addition (mulAddEntry s)
  addInput : (stackPoint (pointOperands .addition (mulAddEntry s)) 0).point =
    (pointAt (mulDoubled s) (mulAdded s).sp).point
  baseInput : (stackPoint (pointOperands .addition (mulAddEntry s)) 128).point = q
  addOutput : (pointOperands .addition (mulAddEntry s)).readReg64 .x19 = (mulAdded s).sp + 128#64
  unselected : (pointAt (mulAdded s) (mulAdded s).sp).point =
    (pointAt (mulDoubled s) (mulAdded s).sp).point

private theorem pointAt_agrees {s t : Arm64.State} (p : Word) (same : s.mem = t.mem) :
    pointAt s p = pointAt t p := by
  unfold pointAt fieldAt
  rw [same]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulRound_result {base s q} (place : MulRoundPlacement base s) (data : MulRoundData s q)
    (i : Fin 256) (counter : (mulAdded s).readReg64 .x21 = BitVec.ofNat 64 i.val) :
    accumulator (mulRound s) =
      if scalarSelected (mulAdded s) then add (double (accumulator s)) q else double (accumulator s) := by
  have doubled := pointDoubled_result place.double data.doubleSlots data.doubleLiteral data.doubleReturn
  rw [data.doubleInput, data.doubleOutput] at doubled
  rw [show pointReturned .doubling (mulDoubleEntry s) = mulDoubled s by unfold mulDoubled; rfl] at doubled
  have added := pointAdded_result place.add data.addSlots data.addLiteral data.addReturn
  rw [data.addInput, data.baseInput, data.addOutput, doubled] at added
  rw [show pointReturned .addition (mulAddEntry s) = mulAdded s by unfold mulAdded; rfl] at added
  let bit := scalarSelected (mulAdded s)
  have mask := mulMask_effect (mulAdded s) place.scalar
  have selected := selectPrefix_effect (mulMasked s) bit place.select 16 (by decide)
  have output := selectPrefix_point (mulMasked s) bit place.select
  have selectedCounter : (mulSelected s).readReg64 .x21 = BitVec.ofNat 64 i.val :=
    selected.index.trans (mask.index.trans counter)
  have latch := mulLatch_effect (mulSelected s) i selectedCounter
  unfold accumulator
  rw [show (mulRound s).sp = _ from latch.sp, show (mulSelected s).sp = _ from selected.stack,
    pointAt_agrees _ (show (mulRound s).mem = (mulSelected s).mem from latch.mem),
    show pointAt (mulSelected s) (mulMasked s).sp = _ from output,
    show (mulMasked s).sp = _ from mask.stack,
    pointAt_agrees _ (show (mulMasked s).mem = (mulAdded s).mem from mask.mem)]
  change (pointAt (mulAdded s) ((mulAdded s).sp + if bit then 128#64 else 0#64)).point =
    if bit then add (double (accumulator s)) q else double (accumulator s)
  cases h : bit
  · simpa only [Bool.false_eq_true, if_false, BitVec.add_zero, data.unselected] using doubled
  · exact added

structure MulReferencePlacement (base : Word) (s : Arm64.State) (q : ExtendedPoint) (scalar : Nat) : Prop where
  initial : accumulator (mulEntered s) = prefixPoint q scalar 256 0
  data : ∀ i < 256, MulRoundData (mulPrefix s i) q
  counter : ∀ i < 256, (mulAdded (mulPrefix s i)).readReg64 .x21 = BitVec.ofNat 64 (255 - i)
  bit : ∀ i < 256, scalarSelected (mulAdded (mulPrefix s i)) = decide (scalar / 2 ^ (255 - i) % 2 = 1)

attribute [local irreducible] mulPrefix accumulator

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulPrefix_reference {base s q scalar} (path : PointMulPlacement base s)
    (input : MulReferencePlacement base s q scalar) (n : Nat) (bound : n ≤ 256) :
    accumulator (mulPrefix s n) = prefixPoint q scalar 256 n := by
  induction n with
  | zero => simpa only [mulPrefix] using input.initial
  | succ n ih =>
    have valid : n < 256 := by omega
    have step := mulRound_result (path.round ⟨n, valid⟩) (input.data n valid)
      ⟨255 - n, by omega⟩ (input.counter n valid)
    rw [mulPrefix, step, ih (by omega), input.bit n valid, prefixPoint_next _ _ _ _ valid]
    have index : 256 - (n + 1) = 255 - n := by omega
    rw [index]
    by_cases bit : scalar / 2 ^ (255 - n) % 2 = 1 <;> simp [bit]

end Crypto.Ed25519.PublicKey.ARM64
