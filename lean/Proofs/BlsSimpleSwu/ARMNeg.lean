import Proofs.BlsSimpleSwu.ARMNegValue
import Proofs.BlsG2Uncompress.ARMNegBody

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted)
open Crypto.BlsG2Neg.ARM64 (fp2_decodes)
open Crypto.BlsG2Uncompress.ARM64.Neg (Outcome verified)
open Crypto.BlsFp2NegStandard.ARM64 (resultAddr leftAddr fieldRegion)
open Crypto.BlsFp6Neg (readFp2)

variable {base : Address} {s t : State} {op : Negation}

theorem neg_exit (c : Invocation base) (h : NegReady base c.cpu s op)
    (res : Outcome (negInvocation c h) t) : NegResult base c.cpu s t op := by
  let e := entered op.site s
  have edge := entered_effect op.site base s h.cursor.pc
  obtain ⟨src,dst⟩ := neg_geometry h
  have lhs : leftAddr e = op.source.addr (layout base c.cpu) := congrArg Region.base src
  have rhs : resultAddr e = (op.dest base c.cpu).base := congrArg Region.base dst
  refine ⟨⟨res.ret,res.stack,res.running,res.saved.regs 19 (by decide),
    res.saved.regs 20 (by decide),res.saved.regs 21 (by decide)⟩,?_,?_⟩
  · apply values_element _ (negate_reduced (read (layout base c.cpu) s.mem op.source))
    have out := res.value
    change (readFp2 t.mem (resultAddr e)).bytes = element
      (BlsFp2NegStandard.reference (readFp2 e.mem (leftAddr e)).bytes) at out
    rw [lhs,rhs,edge.memory,bytes_element (readFp2 s.mem _)] at out
    exact out
  · intro p away
    apply res.frame
    change ¬(fieldRegion (resultAddr e)).Contains p
    rw [dst]; exact away

theorem paired_neg (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : NegReady base a.cpu s op) (hb : NegReady base b.cpu t op) :
    ∃ sa sb ev, ev.length ≤ 63 ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      NegResult base a.cpu s sa op ∧ NegResult base b.cpu t sb op ∧
      ∃ trace, LinkedExecution (imageAt base) (entered op.site s) trace sa ∧
        LinkedExecution (imageAt base) (entered op.site t) trace sb := by
  obtain ⟨ea, pa, length, ra⟩ := verified (negInvocation a ha)
  obtain ⟨eb, pb, _, rb⟩ := verified (negInvocation b hb)
  have da := entered_effect op.site base s ha.cursor.pc
  have db := entered_effect op.site base t hb.cursor.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 976#64) same.stack
  have pos := ha.cursor.stack.trans (work.trans hb.cursor.stack.symm)
  have dest : (op.dest base a.cpu).base = (op.dest base b.cpu).base := by
    cases op
    · exact operand_same same (.work 4)
    · exact congrArg (· + 96#64) same.outputAddress
  have equal : ea = eb := by
    apply BlsFp2NegStandard.ARM64.public_trace pa pb
    refine ⟨da.pc.trans db.pc.symm, da.stack.trans (pos.trans db.stack.symm), ?_⟩
    intro r member
    simp [BlsFpNeg.ARM64.publicArgs] at member
    rcases member with rfl | rfl | rfl
    · exact (congrArg Region.base (neg_geometry ha).1).trans
        ((operand_same same op.source).trans (congrArg Region.base (neg_geometry hb).1).symm)
    · exact (congrArg Region.base (neg_geometry ha).2).trans
        (dest.trans (congrArg Region.base (neg_geometry hb).2).symm)
    · exact da.link.trans db.link.symm
  have pathA := replay_linked (imageAt := imageAt base) (routine := .negate) pa
    (checkStraightLine_permitted fp2_decodes)
  have pathB := replay_linked (imageAt := imageAt base) (routine := .negate) pb
    (checkStraightLine_permitted fp2_decodes)
  have callB := hb.call.1
  rw [← work] at callB
  rw [← equal] at pathB
  refine ⟨_, _, _, ?_, ha.call.1.append pathA, callB.append pathB, neg_exit a ha ra, neg_exit b hb rb, _, pathA, pathB⟩
  rw [List.length_append, invoke_events_length]
  apply Nat.le_trans _ (Nat.add_le_add_left length 3)
  exact Nat.add_le_add_right (by cases op <;> decide) _

#print axioms neg_exit
#print axioms paired_neg

end Crypto.BlsSimpleSwu.ARM64
