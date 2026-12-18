import Proofs.BlsSimpleSwu.RISCVInverseAdmission
import Proofs.BlsFp2Inverse.RISCVSerial
import Proofs.BlsSimpleSwu.RISCVWrite

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp2Inverse (inputArea outputArea)
open Crypto.BlsFp2Inverse.RISCV64 (SerialResult instructionBound)
open Crypto.BlsFp2Inverse.RISCV64 renaming layout → invLayout

variable {base : Addr} {s t : CPU} {op : Inversion}

def Inversion.result (op : Inversion) (origin current : CPU) :=
  invert (read (layout origin) current.mem op.lhs)

private theorem inv_value (x : BlsFp2Add.Coefficients) (h : BlsFp6Mul.reduced x.values) :
    BlsFp2Inverse.reference x.bytes = invert x.values := by
  simp only [invert, BlsFp2Inverse.reference, BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words,
    element_bytes _ h]
  rfl


theorem inverse_write (c : Invocation base) (p : InverseReady base c.cpu s op)
    {ev : List (List Access)}
    (path : Path c.cpu (entered op.site base s) ev t)
    (ans : SerialResult (inverseInvocation c p) t) :
    Wrote base c.cpu s t op.site op.target (op.result c.cpu s) := by
  let e := entered op.site base s
  have arg := entered_effect op.site base s
  have geo := inverse_geometry p
  have exit : ChildExit e t :=
    ⟨ans.returns, ans.stack, ans.kept 9 (by decide), ans.kept 18 (by decide), ans.kept 19 (by decide)⟩
  refine LocalState.write c p.toLocalState exit path ?_ ?_
  · have val := ans.value
    change (BlsFp2Inverse.RISCV64.coefficients t.mem (outputArea (invLayout e)).base).values =
      BlsFp2Inverse.reference (BlsFp2Inverse.RISCV64.coefficients e.mem (inputArea (invLayout e)).base).bytes at val
    rw [geo.dst, geo.src, show e.mem = s.mem from arg.memory] at val
    exact val.trans (inv_value _ p.canonical)
  · intro a off away
    apply ans.frame
    · rw [show (inverseInvocation c p).cpu = e from rfl, geo.scratch]
      exact fun m => off (child_inside c 1248 (by decide) m)
    · rw [show (inverseInvocation c p).cpu = e from rfl, geo.dst]
      exact away

theorem paired_inverse (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : InverseReady base a.cpu s op) (hb : InverseReady base b.cpu t op) :
    ∃ ev sa sb, ev.length ≤ 6 + instructionBound ∧
      Path a.cpu s ev sa ∧ Path b.cpu t ev sb ∧
      Wrote base a.cpu s sa op.site op.target (op.result a.cpu s) ∧
      Wrote base b.cpu t sb op.site op.target (op.result b.cpu t) := by
  obtain ⟨front,len,left,right⟩ := invoke_path a b op.site ha.toLocalState hb.toLocalState
  have da := entered_effect op.site base s
  have db := entered_effect op.site base t
  have publicArgs : BlsFp2Inverse.RISCV64.Public (entered op.site base s) (entered op.site base t) :=
    ⟨da.pc.trans db.pc.symm, entered_stack (site := op.site) same ha.cursor hb.cursor,
      (congrArg Region.base (inverse_geometry ha).src).trans
        ((operand_same same op.lhs).trans (congrArg Region.base (inverse_geometry hb).src).symm),
      (congrArg Region.base (inverse_geometry ha).dst).trans
        ((operand_same same (.work op.target)).trans (congrArg Region.base (inverse_geometry hb).dst).symm),
      da.link.trans db.link.symm⟩
  obtain ⟨u,v,ev,n,pa,pb,sa,sb⟩ := BlsFp2Inverse.RISCV64.paired (inverseInvocation a ha)
    (inverseInvocation b hb) publicArgs
  have x := (Trail.inverse (origin := a.cpu) (congrArg inverseAt a.pc.symm) rfl pa).withFixed
    (sa.kept 3 (by decide)) (sa.kept 4 (by decide))
  have y := (Trail.inverse (origin := b.cpu) (congrArg inverseAt b.pc.symm) rfl pb).withFixed
    (sb.kept 3 (by decide)) (sb.kept 4 (by decide))
  refine ⟨_,u,v,?_,left.append x,right.append y, inverse_write a ha x sa, inverse_write b hb y sb⟩
  rw [List.length_append]
  exact Nat.add_le_add len n

#print axioms inverse_write
#print axioms paired_inverse

end Crypto.BlsSimpleSwu.RISCV64
