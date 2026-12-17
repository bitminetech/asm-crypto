import Proofs.BlsG2Uncompress.RISCVFiniteExit

set_option maxRecDepth 24000
set_option maxHeartbeats 620000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


structure FiniteLayout (base : Addr) (s : CPU) : Prop where
  curve : CurvePlacement base (finiteEntry s)
  sign : SignRoom base (finiteEntry s)
  z : ZAccess base (finiteEntry s)
  negate : NegPlacement (negEntry base (finiteEntry s))
  output : OutputWritable s

inductive Successful (base : Addr) (s : CPU) : List (List Access) → CPU → Prop where
  | run {front sign stores copy tail a b t}
      (curvePath : ThroughRoot base (finiteEntry s) front a) (bit : SignStep base a sign b)
      (z : Replay base b stores (zStored b))
      (out : Replay base (zStored b) copy (compared (zStored b)))
      (exit : FiniteExit base (compared (zStored b)) tail t) :
      Successful base s (front ++ sign ++ stores ++ copy ++ tail) t

def finiteBound := curveLimit + (5 + BlsFp2SignBit.RISCV64.StandardCall.stepBound) + 200 + 320 + 280

theorem success_paired (left : FiniteCaller base s) (right : FiniteCaller base t)
    (la : FiniteLayout base s) (lb : FiniteLayout base t)
    (same : ParsePublic (finiteEntry s) (finiteEntry t)) {hi lo : FieldElement} {y : Nat × Nat}
    (highOk : coefficient true (finiteEntry s) = some hi)
    (lowOk : coefficient false (finiteEntry s) = some lo)
    (good : rootChoice ⟨lo,hi⟩ = some y) :
    ∃ ev u v, ev.length ≤ finiteBound ∧ Successful base s ev u ∧ Successful base t ev v ∧
      FiniteResult s u ∧ FiniteResult t v := by
  obtain ⟨_, _, _, n0, p0, q0, x0, y0⟩ :=
    through_root_paired left.initial right.initial la.curve lb.curve same highOk lowOk
  have sp := same.flow.regs 2#5 (by decide)
  obtain ⟨_, _, _, n1, p1, q1, x1, y1⟩ := sign_step_paired x0 y0 la.sign lb.sign
    la.curve.limits lb.curve.limits sp good
  obtain ⟨_, n2, p2, q2, x2, y2⟩ := z_paired x1 y1 la.z lb.z la.curve.limits lb.curve.limits same
  have accessA := (publish_access left.memory la.output).advance x2.stable x2.anchors
  have accessB := (publish_access right.memory lb.output).advance y2.stable y2.anchors
  obtain ⟨_, n3, p3, q3⟩ := publish_paired accessA accessB x2.pc y2.pc x2.ready y2.ready
    (x2.anchors.stack.trans (sp.trans y2.anchors.stack.symm))
    (x2.anchors.output.trans ((same.flow.regs 18#5 (by decide)).trans y2.anchors.output.symm))
    (x2.anchors.header.trans ((same.flow.regs 19#5 (by decide)).trans y2.anchors.header.symm))
  have x3 := x2.commit left.memory la.output p3
  have y3 := y2.commit right.memory lb.output q3
  have answer := left.after_parse highOk lowOk
  rw [good, Option.map_some] at answer
  obtain ⟨_, u, v, n4, p4, q4, doneA, doneB⟩ :=
    finite_exit_paired left right same x3 y3 la.negate lb.negate answer
  refine ⟨_, u, v, ?_, .run p0 p1 p2 p3 p4, .run q0 q1 q2 q3 q4, doneA, doneB⟩
  simp only [List.length_append]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add n0 n1) n2) n3) n4

#print axioms success_paired

end Crypto.BlsG2Uncompress.RISCV64
