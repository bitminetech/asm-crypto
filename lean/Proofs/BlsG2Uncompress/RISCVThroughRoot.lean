import Proofs.BlsG2Uncompress.RISCVWorkFrame

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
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


structure CurvePlacement (base : Addr) (s : CPU) : Prop where
  limits : FrameLimits s
  square : SquarePlacement (squareEntry base s)
  cube : MulPlacement (cubeEntry base s)
  add : AddPlacement (addLayout base s)
  root : RootRoom base s

def curveLimit : Nat := parseLimit + (5 + BlsFp2SquareStandard.RISCV64.traceCount) +
  (5 + BlsFp2MulStandard.RISCV64.traceCount) + (5 + BlsFp2AddStandard.RISCV64.stepCount) +
  (5 + BlsFp2Sqrt.RISCV64.instructionBound + 1)

inductive ThroughRoot (base : Addr) (s : CPU) : List (List Access) → CPU → Prop where
  | run {ea eb ec ed ee a b c d t} (parse : Parsing base s false ea a) (square : SquareStep base a eb b)
      (cube : CubeStep base b ec c) (add : AddStep base c ed d) (root : RootStep base d ee t) :
      ThroughRoot base s (ea ++ eb ++ ec ++ ed ++ ee) t

structure AfterRoot (base : Addr) (s t : CPU) (x : Element) : Prop extends RootResult base s t x where
  work : WorkFrame s s t

theorem through_root_paired (left : ParseStart base s) (right : ParseStart base t)
    (ca : CurvePlacement base s) (cb : CurvePlacement base t)
    (same : ParsePublic s t) {hi lo : FieldElement}
    (highOk : coefficient true s = some hi) (lowOk : coefficient false s = some lo) :
    ∃ ev u v, ev.length ≤ curveLimit ∧ ThroughRoot base s ev u ∧ ThroughRoot base t ev v ∧
      AfterRoot base s u ⟨lo,hi⟩ ∧ AfterRoot base t v ⟨lo,hi⟩ := by
  have sp := same.flow.regs 2#5 (by decide)
  obtain ⟨_, _, _, n0, p0, q0, x0, y0⟩ := paired_square_input left right same highOk lowOk
  obtain ⟨_, _, _, n1, p1, q1, x1, y1⟩ := square_paired x0 y0 ca.square cb.square sp
  obtain ⟨_, _, _, n2, p2, q2, x2, y2⟩ := cube_paired x1 y1 ca.cube cb.cube sp
  obtain ⟨_, _, _, n3, p3, q3, x3, y3⟩ := add_paired x2 y2 ca.add cb.add left.space right.space sp
  obtain ⟨_, _, _, n4, p4, q4, x4, y4⟩ := root_paired x3 y3 ca.root cb.root left.space right.space same
  refine ⟨_, _, _, ?_, .run p0 p1 p2 p3 p4, .run q0 q1 q2 q3 q4, ⟨x4, ?_⟩, ⟨y4, ?_⟩⟩
  · simp only [List.length_append]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add n0 n1) n2) n3) n4
  · exact ((((p0.work left ca.limits).trans (p1.work x0.anchors ca.limits)).trans
      (p2.work x1.anchors ca.limits)).trans (p3.work x2.anchors ca.limits)).trans (p4.work x3.anchors ca.limits)
  · exact ((((q0.work right cb.limits).trans (q1.work y0.anchors cb.limits)).trans
      (q2.work y1.anchors cb.limits)).trans (q3.work y2.anchors cb.limits)).trans (q4.work y3.anchors cb.limits)

theorem finite_path_expression (solve : Element → Option (Nat × Nat)) (head : UInt8) (hi lo : FieldElement) :
    finiteWith solve head (some hi) (some lo) = (solve ⟨lo, hi⟩).map (Crypto.BlsG2Uncompress.finish head ⟨lo, hi⟩) :=
  rfl

theorem FiniteCaller.after_parse (caller : FiniteCaller base s) {hi lo : FieldElement}
    (highOk : coefficient true (finiteEntry s) = some hi)
    (lowOk : coefficient false (finiteEntry s) = some lo) :
    reference (callerBytes s) = (rootChoice ⟨lo,hi⟩).map
      (Crypto.BlsG2Uncompress.finish (callerBytes s)[0] ⟨lo,hi⟩) := by
  rw [coefficient, finite_input caller.memory] at highOk lowOk
  change BlsFpFromBytes.reference (highBytes (callerBytes s)) = some hi at highOk
  change BlsFpFromBytes.reference (lowBytes (callerBytes s)) = some lo at lowOk
  rw [finite_reference _ caller.compressed caller.ordinary, highOk, lowOk, finitePath, finite_path_expression, rootChoice]

#print axioms through_root_paired
#print axioms finite_path_expression
#print axioms FiniteCaller.after_parse

end Crypto.BlsG2Uncompress.RISCV64
