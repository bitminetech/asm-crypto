import Proofs.BlsSimpleSwu.ARMSquareAdmission
import Proofs.BlsSimpleSwu.ARMWrite

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp6Mul (product reduced fp2_mul)
open Crypto.BlsFp2SquareStandard.ARM64 (CallRun call_length stepCount complete full_run public_trace)
open Crypto.BlsFp2SquareStandard.ARM64 renaming layout → squareLayout

variable {base : Address} {s t : State} {op : Square}

private theorem square_result (x : BlsFp2Add.Coefficients) (canonical : reduced x.values) :
    BlsFp2SquareStandard.ethlibReference x.bytes = product x.values x.values := by
  simp only [BlsFp2SquareStandard.ethlibReference, BlsFp2Add.Coefficients.bytes,
    BlsFpNeg.ofLE_words, fp2_mul]
  change product (BlsFp6Mul.fromFp2 (BlsFp6Mul.toFp2 x.values))
    (BlsFp6Mul.fromFp2 (BlsFp6Mul.toFp2 x.values)) = _
  rw [encode_decode _ canonical]

def Square.result (op : Square) (base : Address) (origin current : State) :=
  let x := read (layout base origin) current.mem op.source
  product x x

theorem square_step (c : Invocation base) (p : SquareReady base c.cpu s op) :
    let entry := entered op.site s
    ∃ ev, LinkedExecution (imageAt base) entry ev (complete entry) ∧
      CallRun (squareAt base) entry ev ∧
      Wrote base c.cpu s (complete entry) op.site op.target (op.result base c.cpu s) := by
  let child := squareInvocation c p
  let entry := entered op.site s
  let out := complete entry
  have arg := entered_effect op.site base s p.cursor.pc
  have geo := square_geometry p
  obtain ⟨ev, act, ok, observed, frameKept⟩ := full_run child
  have path : LinkedExecution (imageAt base) entry ev out := embed_square act
  have exit : ChildExit op.site s out :=
    ⟨ok.returns, ok.stack, ok.live, ok.saved 2, ok.saved 3, ok.saved 4⟩
  refine ⟨ev, path, observed, LocalState.write c p.toLocalState exit path ?_ ?_⟩
  · have arithmetic := ok.value
    change (readFp2 out.mem (squareLayout entry).output).values =
      BlsFp2SquareStandard.ethlibReference (readFp2 entry.mem (squareLayout entry).input).bytes at arithmetic
    rw [geo.dest, geo.arg, arg.memory] at arithmetic
    exact arithmetic.trans (square_result _ p.canonical)
  · intro a off away
    apply frameKept
    rintro (dst | spill)
    · apply away
      change (BlsFp2Mul.pairRegion (squareLayout entry).output).Contains a at dst
      rw [geo.dest] at dst
      rw [Operand.area]
      exact dst
    · apply off
      apply child_inside c 320 (by decide)
      rw [← geo.scratch]
      exact spill

theorem paired_square (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : SquareReady base a.cpu s op) (hb : SquareReady base b.cpu t op) :
    ∃ sa sb ev, ev.length = 3 + stepCount ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      Wrote base a.cpu s sa op.site op.target (op.result base a.cpu s) ∧
      Wrote base b.cpu t sb op.site op.target (op.result base b.cpu t) := by
  have left := (LocalState.call (site := op.site) ha.toLocalState).1
  have right := (LocalState.call (site := op.site) hb.toLocalState).1
  have da := entered_effect op.site base s ha.cursor.pc
  have db := entered_effect op.site base t hb.cursor.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 976#64) same.stack
  have pos := ha.cursor.stack.trans (work.trans hb.cursor.stack.symm)
  have publicArgs : BlsFp2SquareStandard.ARM64.SamePublic (entered op.site s) (entered op.site t) :=
    ⟨da.pc.trans db.pc.symm, da.stack.trans (pos.trans db.stack.symm),
      (square_geometry ha).arg.trans ((operand_same same op.source).trans (square_geometry hb).arg.symm),
      (square_geometry ha).dest.trans ((operand_same same (.work op.target)).trans (square_geometry hb).dest.symm),
      da.link.trans db.link.symm⟩
  obtain ⟨e, pa, oa, sa⟩ := square_step a ha
  obtain ⟨f, pb, ob, sb⟩ := square_step b hb
  have sameTrace := public_trace (squareInvocation a ha) (squareInvocation b hb) publicArgs oa ob
  rw [← work] at right
  rw [← sameTrace] at pb
  refine ⟨_, _, _, ?_, left.append pa, right.append pb, sa, sb⟩
  rw [List.length_append, invoke_events_length, call_length oa]
  cases op <;> rfl

#print axioms square_step
#print axioms paired_square

end Crypto.BlsSimpleSwu.ARM64
