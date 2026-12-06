import Proofs.Ed25519PublicKey.X86PointSelectLoop
import Proofs.Ed25519PublicKey.X86PointMaskResult
import Proofs.Ed25519PublicKey.X86PointMulLatch

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey (ExtendedPoint add double prefixPoint prefixPoint_next prefixPoint_complete)

def accumulator (s : Cpu) : ExtendedPoint := (pointAt s (s.regs.get .rsp)).point

attribute [local irreducible] mulAdded mulDoubled mulAddEntry mulDoubleEntry pointOperands selectPrefix

structure MulRoundData (authority : Authority) (s : Cpu) (q : ExtendedPoint) : Prop where
  doubleAccess : PointDataPlacement .doubling (mulDoubleEntry s)
  doubleSlots : PointSlots .doubling (pointOperands .doubling (mulDoubleEntry s))
  doubleLiteral : CoefficientReads .doubling (mulDoubleEntry s)
  doubleLive : (pointWorked .doubling (mulDoubleEntry s)).ms = none
  doubleReturn : PointReturnCanonical .doubling (mulDoubleEntry s)
  doubleInput : (stackPoint (pointOperands .doubling (mulDoubleEntry s)) 0).point = accumulator s
  doubleOutput : (pointOperands .doubling (mulDoubleEntry s)).regs.get .rbx = (mulAdded s).regs.get .rsp
  addAccess : PointDataPlacement .addition (mulAddEntry s)
  addSlots : PointSlots .addition (pointOperands .addition (mulAddEntry s))
  addLiteral : CoefficientReads .addition (mulAddEntry s)
  addLive : (pointWorked .addition (mulAddEntry s)).ms = none
  addReturn : PointReturnCanonical .addition (mulAddEntry s)
  addInput : (stackPoint (pointOperands .addition (mulAddEntry s)) 0).point =
    (pointAt (mulDoubled s) ((mulAdded s).regs.get .rsp)).point
  baseInput : (stackPoint (pointOperands .addition (mulAddEntry s)) 128).point = q
  addOutput : (pointOperands .addition (mulAddEntry s)).regs.get .rbx = (mulAdded s).regs.get .rsp + 128#64
  unselected : (pointAt (mulAdded s) ((mulAdded s).regs.get .rsp)).point =
    (pointAt (mulDoubled s) ((mulAdded s).regs.get .rsp)).point
  addedLive : (mulAdded s).ms = none
  selectCanon : canonical (mulMasked (mulAdded s)).rip = true
  latchCanon : canonical ((mulSelected s).rip - 101#64) = true

private theorem pointAt_agrees {s t : Cpu} (p : Val) (same : s.mem = t.mem) :
    pointAt s p = pointAt t p := by
  unfold pointAt fieldAt Crypto.X25519.Add.X86_64.memoryWords
  rw [same]

set_option maxRecDepth 8192 in
theorem latchStack (s : Cpu) (live : s.ms = none) (legal : canonical (s.rip - 101#64) = true) :
    (run mulLatchCode s).regs.get .rsp = s.regs.get .rsp := by
  let decrement := Crypto.X25519.Invert.X86_64.decrement
  let tick := step decrement s
  have effect := Crypto.X25519.Invert.X86_64.decrement_effect s live
  have active : tick.ms = none := (congrArg Cpu.ms effect).trans live
  have branchPC : tick.rip + 2#64 + (-107#64) = s.rip - 101#64 := by
    rw [show tick.rip = _ from congrArg Cpu.rip effect, BitVec.add_assoc, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have target : canonical (tick.rip + 2#64 + (-107#64)) = true := branchPC.symm ▸ legal
  have code : run mulLatchCode s = step ⟨.jcc .ge (-107#64), 2⟩ tick := rfl
  rw [code, step_jcc _ _ active (fun _ => target)]
  change (step decrement s).regs.get .rsp = _
  rw [effect, Regs.get_set_ne _ _ _ _ (by decide)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulRound_result {base authority s q} (place : MulRoundPlacement base authority s) (data : MulRoundData authority s q)
    (i : Fin 256) (counter : (mulAdded s).regs.get .r12 = BitVec.ofNat 64 i.val) :
    accumulator (mulRound s) =
      if scalarSelected (mulAdded s) then add (double (accumulator s)) q else double (accumulator s) := by
  have doubled := pointDoubled_result place.doubleCore data.doubleAccess data.doubleSlots
    data.doubleLiteral data.doubleLive data.doubleReturn
  rw [data.doubleInput, data.doubleOutput] at doubled
  rw [show pointReturned .doubling (mulDoubleEntry s) = mulDoubled s by unfold mulDoubled; rfl] at doubled
  have added := pointAdded_result place.addCore data.addAccess data.addSlots data.addLiteral data.addLive data.addReturn
  rw [data.addInput, data.baseInput, data.addOutput, doubled] at added
  rw [show pointReturned .addition (mulAddEntry s) = mulAdded s by unfold mulAdded; rfl] at added
  let bit := scalarSelected (mulAdded s)
  have mask := mulMasked_effect (mulAdded s) data.addedLive
  have selectReady : SelectLoopPlacement (mulMasked (mulAdded s)) bit := ⟨mask.live, data.selectCanon, mask.cursor, mask.mask⟩
  have selected := selectPrefix_effect (mulMasked (mulAdded s)) bit selectReady 16 (by decide)
  have output := selectPrefix_point (mulMasked (mulAdded s)) bit selectReady
  have selectedCounter : (mulSelected s).regs.get .r12 = BitVec.ofNat 64 i.val :=
    (show (mulSelected s).regs.get .r12 = _ from selected.index).trans (mask.index.trans counter)
  have running : (mulSelected s).ms = none := selected.live
  have latch := mulLatch_effect (mulSelected s) i running selectedCounter data.latchCanon
  have stack := latchStack (mulSelected s) running data.latchCanon
  unfold accumulator
  rw [show (mulRound s).regs.get .rsp = _ from stack, show (mulSelected s).regs.get .rsp = _ from selected.stack,
    pointAt_agrees _ (show (mulRound s).mem = (mulSelected s).mem from latch.2.2),
    show pointAt (mulSelected s) ((mulMasked (mulAdded s)).regs.get .rsp) = _ from output,
    show (mulMasked (mulAdded s)).regs.get .rsp = _ from mask.stack,
    pointAt_agrees _ (show (mulMasked (mulAdded s)).mem = (mulAdded s).mem from mask.memory)]
  change (pointAt (mulAdded s) ((mulAdded s).regs.get .rsp + if bit then 128#64 else 0#64)).point =
    if bit then add (double (accumulator s)) q else double (accumulator s)
  cases h : bit
  · simpa only [Bool.false_eq_true, if_false, BitVec.add_zero, data.unselected] using doubled
  · exact added

structure MulReferencePlacement (authority : Authority) (s : Cpu) (q : ExtendedPoint) (scalar : Nat) : Prop where
  initial : accumulator (mulEntered s) = prefixPoint q scalar 256 0
  data : ∀ i < 256, MulRoundData authority (mulPrefix s i) q
  counter : ∀ i < 256, (mulAdded (mulPrefix s i)).regs.get .r12 = BitVec.ofNat 64 (255 - i)
  bit : ∀ i < 256, scalarSelected (mulAdded (mulPrefix s i)) = decide (scalar / 2 ^ (255 - i) % 2 = 1)

attribute [local irreducible] mulPrefix accumulator

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem mulPrefix_reference {base authority s q scalar} (path : PointMulPlacement base authority s)
    (input : MulReferencePlacement authority s q scalar) (n : Nat) (bound : n ≤ 256) :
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

end Crypto.Ed25519.PublicKey.X86_64
