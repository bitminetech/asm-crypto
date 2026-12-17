import Proofs.BlsG2Uncompress.ARMNegExit

set_option maxRecDepth 18000
set_option maxHeartbeats 2800000

namespace Crypto.BlsG2Uncompress.ARM64
open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFp2Add (Element)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted)
open Crypto.BlsG2Neg.ARM64 (fp2_decodes)

variable {base : Address} {s t : State} {x : Element} {y : Nat × Nat}

theorem paired_neg (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : Published base a.cpu s x y 0x2c0) (hb : Published base b.cpu t x y 0x2c0) :
    ∃ sa sb ev, ev.length ≤ 63 ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      ReadyReturn base a.cpu sa (inverted x y) ∧ ReadyReturn base b.cpu sb (inverted x y) := by
  obtain ⟨ea, pa, length, ra⟩ := Neg.verified (negInvocation a ha)
  obtain ⟨eb, pb, _, rb⟩ := Neg.verified (negInvocation b hb)
  have da := entered_effect .negate base s ha.cursor.pc
  have db := entered_effect .negate base t hb.cursor.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 496#64) same.stack
  have pos := ha.cursor.stack.trans (work.trans hb.cursor.stack.symm)
  have dest := ha.cursor.outputPointer.trans (same.outputAddress.trans hb.cursor.outputPointer.symm)
  have equal : ea = eb := by
    apply BlsFp2NegStandard.ARM64.public_trace pa pb
    refine ⟨da.pc.trans db.pc.symm, da.stack.trans (pos.trans db.stack.symm), ?_⟩
    intro r member
    simp [BlsFpNeg.ARM64.publicArgs] at member
    rcases member with rfl | rfl | rfl
    · exact da.first.trans ((congrArg (· + 96#64) pos).trans db.first.symm)
    · exact da.second.trans ((congrArg (· + 96#64) dest).trans db.second.symm)
    · exact da.link.trans db.link.symm
  have pathA := replay_linked (imageAt := imageAt base) (routine := .negate) pa
    (checkStraightLine_permitted fp2_decodes)
  have pathB := replay_linked (imageAt := imageAt base) (routine := .negate) pb
    (checkStraightLine_permitted fp2_decodes)
  have callB := hb.invoke.1
  rw [← work] at callB
  rw [← equal] at pathB
  refine ⟨_, _, _, ?_, ha.invoke.1.append pathA, callB.append pathB, neg_exit a ha pathA ra, neg_exit b hb pathB rb⟩
  rw [List.length_append, invoke_events_length]
  exact Nat.add_le_add_left length 3

#print axioms paired_neg

end Crypto.BlsG2Uncompress.ARM64
