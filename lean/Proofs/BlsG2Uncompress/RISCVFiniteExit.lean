import Proofs.BlsG2Uncompress.RISCVReturnFinite

set_option maxRecDepth 24000
set_option maxHeartbeats 540000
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


open Crypto.BlsFp2NegStandard.RISCV64 (observation public_trace)

variable {x : Element} {y : Nat × Nat}

inductive FiniteExit (base : Addr) (s : CPU) : List (List Access) → CPU → Prop where
  | direct {tail} (exit : Replay base s tail (returned true s)) :
      FiniteExit base s tail (returned true s)
  | corrected {head tail t} (start : Replay base s head (negEntry base s))
      (neg : NegCall (negEntry base s) t) (exit : Replay base t tail (returned true t)) :
      FiniteExit base s (head ++ observation (negEntry base s) ++ tail) (returned true t)

theorem finite_exit_paired (left : FiniteCaller base s) (right : FiniteCaller base t)
    (same : ParsePublic (finiteEntry s) (finiteEntry t))
    (ha : Committed base s a x y) (hb : Committed base t b x y)
    (roomA : NegPlacement (negEntry base (finiteEntry s)))
    (roomB : NegPlacement (negEntry base (finiteEntry t)))
    (answer : reference (callerBytes s) = some (Crypto.BlsG2Uncompress.finish (callerBytes s)[0] x y)) :
    ∃ ev u v, ev.length ≤ 280 ∧ FiniteExit base a ev u ∧ FiniteExit base b ev v ∧
      FiniteResult s u ∧ FiniteResult t v := by
  have sp := same.flow.regs 2#5 (by decide)
  have output := same.flow.regs 18#5 (by decide)
  have bytes := same.bytes
  rw [finite_input left.memory, finite_input right.memory] at bytes
  have rightAnswer := answer
  rw [bytes] at rightAnswer
  by_cases bit : Matched s y
  · have other : Matched t y := by rw [Matched, ← bytes]; exact bit
    obtain ⟨_, n, p, q, x, y⟩ := return_paired (ha.matched answer bit) (hb.matched rightAnswer other)
      left.memory right.memory sp
    exact ⟨_, _, _, n.trans (by decide), .direct p, .direct q, x, y⟩
  · have other : ¬Matched t y := by rw [Matched, ← bytes]; exact bit
    have posa : a.pc = base + 0x1e2#64 := by rw [ha.pc, if_neg (show signValue y ≠ signWord (callerBytes s)[0] from bit)]
    have posb : b.pc = base + 0x1e2#64 := by rw [hb.pc, if_neg (show signValue y ≠ signWord (callerBytes t)[0] from other)]
    obtain ⟨_, len, pa, pb⟩ := invoke_paired .negate a b posa posb ha.ready.image hb.ready.image
      ha.ready.grants hb.ready.grants
    obtain ⟨ba, imagesA, grantsA⟩ := ha.neg_resources roomA
    obtain ⟨bb, imagesB, grantsB⟩ := hb.neg_resources roomB
    have negA := run_neg ba imagesA grantsA
    have negB := run_neg bb imagesB grantsB
    have pub := neg_same base (ha.anchors.stack.trans (sp.trans hb.anchors.stack.symm))
      (ha.anchors.output.trans (output.trans hb.anchors.output.symm))
    have equal := public_trace ba bb pub
    obtain ⟨_, n, p, q, da, db⟩ := return_paired (ha.corrected left.memory answer bit pa negA)
      (hb.corrected right.memory rightAnswer other pb negB) left.memory right.memory sp
    have first := FiniteExit.corrected pa negA p
    have last := FiniteExit.corrected pb negB q
    rw [← equal] at last
    exact ⟨_, _, _, by rw [List.length_append, List.length_append, neg_length]; omega,
      first, last, da, db⟩

#print axioms finite_exit_paired

end Crypto.BlsG2Uncompress.RISCV64
