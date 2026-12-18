import Proofs.BlsSimpleSwu.RISCVCurveAdmission

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsSwuG.RISCV64 (inputArea outputArea SerialResult instructionBound)

variable {base : Addr} {s t : CPU} {second : Bool}

def curveResult (origin current : CPU) :=
  BlsSwuG.referenceValue (read (layout origin) current.mem (.work 5))

theorem embed_curve {origin : CPU} {events : List (List Access)}
    {call : BlsSwuG.RISCV64.Invocation base} (pc : call.cpu.pc = curveAt origin.pc)
    (path : BlsSwuG.RISCV64.Native call s events t) : Trail origin s events t := by
  induction path with
  | nil => exact .wrapper (.nil _)
  | @segment i _ _ _ _ path =>
    rw [curve_address pc] at path
    exact .segment (.curve i) (BlsSwuG.RISCV64.Image.verified (image := i)) path
  | append _ _ first last => exact .append first last

theorem curve_write (c : Invocation base) (p : CurveReady base c.cpu s second)
    {ev : List (List Access)}
    (path : Path c.cpu (entered (curveSite second) base s) ev t)
    (ans : SerialResult (curveInvocation c p) t) :
    Wrote base c.cpu s t (curveSite second) 4 (curveResult c.cpu s) := by
  let e := entered (curveSite second) base s
  have arg := entered_effect (curveSite second) base s
  have geo : CurveGeometry c.cpu e := curve_geometry c p
  have exit : ChildExit e t :=
    ⟨ans.returns, ans.stack, ans.regs 9 (by decide), ans.regs 18 (by decide), ans.regs 19 (by decide)⟩
  refine LocalState.write c p.toLocalState exit path ?_ ?_
  · have val := ans.value
    change (readFp2 t.mem ((outputArea e).base + 0#64)).values =
      BlsSwuG.referenceValue (readFp2 e.mem ((inputArea e false).base + 0#64)).values at val
    rw [BitVec.add_zero, BitVec.add_zero, geo.dst, geo.src, show e.mem = s.mem from arg.memory] at val
    exact val
  · intro a off away
    apply ans.frame
    · rw [show (curveInvocation c p).cpu = e from rfl, geo.scratch]; exact off
    · rw [show (curveInvocation c p).cpu = e from rfl, geo.dst]; exact away

theorem paired_curve (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : CurveReady base a.cpu s second) (hb : CurveReady base b.cpu t second) :
    ∃ ev sa sb, ev.length ≤ 6 + instructionBound ∧
      Path a.cpu s ev sa ∧ Path b.cpu t ev sb ∧
      Wrote base a.cpu s sa (curveSite second) 4 (curveResult a.cpu s) ∧
      Wrote base b.cpu t sb (curveSite second) 4 (curveResult b.cpu t) := by
  obtain ⟨front,len,left,right⟩ := invoke_path a b (curveSite second) ha.toLocalState hb.toLocalState
  have ga := curve_geometry a ha
  have gb := curve_geometry b hb
  have publicArgs : BlsSwuG.RISCV64.Public (entered (curveSite second) base s)
      (entered (curveSite second) base t) :=
    ⟨(congrArg Region.base ga.src).trans ((operand_same same (.work 5)).trans (congrArg Region.base gb.src).symm),
      (congrArg Region.base ga.dst).trans ((operand_same same (.work 4)).trans (congrArg Region.base gb.dst).symm),
      entered_stack (site := curveSite second) same ha.cursor hb.cursor,
      (entered_effect (curveSite second) base s).link.trans (entered_effect (curveSite second) base t).link.symm⟩
  obtain ⟨u,v,ev,n,pa,pb,sa,sb⟩ := BlsSwuG.RISCV64.paired (curveInvocation a ha)
    (curveInvocation b hb) publicArgs
  have x := (embed_curve (origin := a.cpu) ga.pc pa).withFixed
    (sa.regs 3 (by decide)) (sa.regs 4 (by decide))
  have y := (embed_curve (origin := b.cpu) gb.pc pb).withFixed
    (sb.regs 3 (by decide)) (sb.regs 4 (by decide))
  refine ⟨_,u,v,?_,left.append x,right.append y,curve_write a ha x sa,curve_write b hb y sb⟩
  rw [List.length_append]
  exact Nat.add_le_add len n

#print axioms embed_curve
#print axioms curve_write
#print axioms paired_curve

end Crypto.BlsSimpleSwu.RISCV64
