import Proofs.BlsSimpleSwu.ARMCurveAdmission
import Proofs.BlsSwuG.ARMPaired

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)

open Crypto.BlsSwuG.ARM64 (SerialResult instructionBound inputArea outputArea)
open Crypto.BlsFp6Neg (readFp2)

variable {base : Address} {s t : State} {second : Bool}

def curveResult (base : Address) (origin current : State) :=
  BlsSwuG.referenceValue (read (layout base origin) current.mem (.work 5))

theorem curve_write (c : Invocation base) (p : CurveReady base c.cpu s second)
    {ev : List Crypto.ARM64.Imported.InstructionObservation}
    (path : LinkedExecution (imageAt base) (entered (curveSite second) s) ev t)
    (ans : SerialResult (curveInvocation c p) t) :
    Wrote base c.cpu s t (curveSite second) 4 (curveResult base c.cpu s) := by
  let e := entered (curveSite second) s
  have arg := entered_effect (curveSite second) base s p.cursor.pc
  have geo := curve_geometry p
  have exit : ChildExit (curveSite second) s t :=
    ⟨ans.returns, ans.abi.stack, ans.live, congrFun ans.abi.nonvolatile 1,
      congrFun ans.abi.nonvolatile 2, congrFun ans.abi.nonvolatile 3⟩
  refine LocalState.write c p.toLocalState exit path ?_ ?_
  · have val := ans.value
    change (readFp2 t.mem ((outputArea e).base + 0#64)).values =
      BlsSwuG.referenceValue (readFp2 e.mem ((inputArea e false).base + 0#64)).values at val
    rw [BitVec.add_zero, BitVec.add_zero, geo.dst, geo.src, arg.memory] at val
    exact val
  · intro a off away
    apply ans.outside
    · rw [show (curveInvocation c p).cpu = e from rfl, geo.dst]
      exact away
    · rw [show (curveInvocation c p).cpu = e from rfl, geo.scratch]
      exact off

theorem paired_curve (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : CurveReady base a.cpu s second) (hb : CurveReady base b.cpu t second) :
    ∃ sa sb ev, ev.length ≤ 3 + instructionBound ∧
      LinkedExecution (imageAt base) s ev sa ∧ LinkedExecution (imageAt base) t ev sb ∧
      Wrote base a.cpu s sa (curveSite second) 4 (curveResult base a.cpu s) ∧
      Wrote base b.cpu t sb (curveSite second) 4 (curveResult base b.cpu t) := by
  have left := (LocalState.call (site := (curveSite second)) ha.toLocalState).1
  have right := (LocalState.call (site := (curveSite second)) hb.toLocalState).1
  have da := entered_effect (curveSite second) base s ha.cursor.pc
  have db := entered_effect (curveSite second) base t hb.cursor.pc
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 976#64) same.stack
  have pos := ha.cursor.stack.trans (work.trans hb.cursor.stack.symm)
  have publicArgs : BlsSwuG.ARM64.SamePublic (entered (curveSite second) s) (entered (curveSite second) t) :=
    ⟨da.stack.trans (pos.trans db.stack.symm),
      (congrArg Region.base (curve_geometry ha).src).trans
        ((operand_same same (.work 5)).trans (congrArg Region.base (curve_geometry hb).src).symm),
      (congrArg Region.base (curve_geometry ha).dst).trans
        ((operand_same same (.work 4)).trans (congrArg Region.base (curve_geometry hb).dst).symm),
      da.link.trans db.link.symm⟩
  obtain ⟨u,v,ev,n,pa,pb,sa,sb⟩ := BlsSwuG.ARM64.paired (curveInvocation a ha)
    (curveInvocation b hb) publicArgs
  rw [← work] at right
  refine ⟨u,v,_,?_,left.append (embed_curve pa),right.append (embed_curve pb),
    curve_write a ha (embed_curve pa) sa, curve_write b hb (embed_curve pb) sb⟩
  rw [List.length_append, invoke_events_length]
  exact Nat.add_le_add_right (by cases second <;> decide) _ |>.trans (Nat.add_le_add_left n 3)

#print axioms curve_write
#print axioms paired_curve

end Crypto.BlsSimpleSwu.ARM64
