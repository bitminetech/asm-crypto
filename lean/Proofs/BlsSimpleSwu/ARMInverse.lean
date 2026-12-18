import Proofs.BlsSimpleSwu.ARMInverseAdmission
import Proofs.BlsFp2Inverse.ARMPaired

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Inverse (inputArea outputArea)
open Crypto.BlsFp2Inverse.ARM64 (SerialResult instructionBound)
open Crypto.BlsFp2Inverse.ARM64 renaming layout → invLayout

variable {base : Address} {s t : State} {op : Inversion}

def Inversion.result (op : Inversion) (base : Address) (origin current : State) :=
  invert (read (layout base origin) current.mem op.lhs)

private theorem inv_value (x : BlsFp2Add.Coefficients) (h : BlsFp6Mul.reduced x.values) :
    BlsFp2Inverse.reference x.bytes = invert x.values := by
  simp only [invert, BlsFp2Inverse.reference, BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words,
    element_bytes _ h]
  rfl

theorem inverse_write (c : Invocation base) (p : InverseReady base c.cpu s op)
    {ev : List Crypto.ARM64.Imported.InstructionObservation}
    (path : LinkedExecution (imageAt base) (entered op.site s) ev t)
    (ans : SerialResult (inverseInvocation c p) t) :
    Wrote base c.cpu s t op.site op.target (op.result base c.cpu s) := by
  let e := entered op.site s
  have arg := entered_effect op.site base s p.cursor.pc
  have geo := inverse_geometry p
  have exit : ChildExit op.site s t :=
    ⟨ans.returns, ans.stack, ans.live, congrFun ans.abi.nonvolatile 1,
      congrFun ans.abi.nonvolatile 2, congrFun ans.abi.nonvolatile 3⟩
  refine LocalState.write c p.toLocalState exit path ?_ ?_
  · have val := ans.value
    change (BlsFp2Mul.coeffs t.mem (outputArea (invLayout e)).base).values =
      BlsFp2Inverse.reference (BlsFp2Mul.coeffs e.mem (inputArea (invLayout e)).base).bytes at val
    rw [geo.dst, geo.src, arg.memory] at val
    exact val.trans (inv_value _ p.canonical)
  · intro a off away
    apply ans.frame
    · rw [show (inverseInvocation c p).cpu = e from rfl, geo.scratch]
      exact fun m => off (child_inside c 1168 (by decide) m)
    · rw [show (inverseInvocation c p).cpu = e from rfl, geo.dst]
      exact away

theorem paired_inverse (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : InverseReady base a.cpu s op) (hb : InverseReady base b.cpu t op) :
    ∃ sa sb ev, ev.length ≤ 3 + instructionBound ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      Wrote base a.cpu s sa op.site op.target (op.result base a.cpu s) ∧
      Wrote base b.cpu t sb op.site op.target (op.result base b.cpu t) := by
  have left := (LocalState.call (site := op.site) ha.toLocalState).1
  have right := (LocalState.call (site := op.site) hb.toLocalState).1
  have da := entered_effect op.site base s ha.cursor.pc
  have db := entered_effect op.site base t hb.cursor.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 976#64) same.stack
  have pos := ha.cursor.stack.trans (work.trans hb.cursor.stack.symm)
  have publicArgs : BlsFp2Inverse.ARM64.SamePublic (entered op.site s) (entered op.site t) :=
    ⟨da.stack.trans (pos.trans db.stack.symm),
      (congrArg Region.base (inverse_geometry ha).src).trans
        ((operand_same same op.lhs).trans (congrArg Region.base (inverse_geometry hb).src).symm),
      (congrArg Region.base (inverse_geometry ha).dst).trans
        ((operand_same same (.work op.target)).trans (congrArg Region.base (inverse_geometry hb).dst).symm),
      da.link.trans db.link.symm⟩
  obtain ⟨u,v,ev,n,pa,pb,sa,sb⟩ := BlsFp2Inverse.ARM64.paired (inverseInvocation a ha)
    (inverseInvocation b hb) publicArgs
  rw [← work] at right
  refine ⟨u,v,_,?_,left.append (embed_inverse pa),right.append (embed_inverse pb),
    inverse_write a ha (embed_inverse pa) sa, inverse_write b hb (embed_inverse pb) sb⟩
  rw [List.length_append, invoke_events_length]
  exact Nat.add_le_add_right (by cases op <;> decide) _ |>.trans (Nat.add_le_add_left n 3)

#print axioms inverse_write
#print axioms paired_inverse

end Crypto.BlsSimpleSwu.ARM64
