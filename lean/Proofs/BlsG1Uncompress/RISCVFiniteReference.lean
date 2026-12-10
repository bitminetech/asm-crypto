import Proofs.BlsG1Uncompress.ReferenceAgreement

set_option maxRecDepth 20000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.BlsFpNeg (FieldElement modulus)
open EthLib.Base.ByteOrder (toLE ofLE)

def finitePoint (input x : FieldElement) (root : Nat) : Crypto.BlsG1Neg.Point :=
  let y := toLE 48 root
  ⟨x, if Crypto.BlsFpSignBit.reference y = BitVec.ofNat 64 (decide (input[0] &&& 0x20 ≠ 0)).toNat
    then y else toLE 48 (Crypto.BlsFpNeg.reference y), toLE 48 (2 ^ 384 % modulus)⟩

/-- The finite wrapper schedule is the pinned EthLib G1 uncompression result. -/
theorem finite_input_reference (input : FieldElement)
    (compressed : input[0] &&& 0x80 ≠ 0) (finite : input[0] &&& 0x40 = 0) :
    reference input = (Crypto.BlsFpFromBytes.reference (input.set 0 (input[0] &&& 0x1f))).bind
      (fun x => (Crypto.BlsFpSqrt.reference (ofLE (rhs x))).map (finitePoint input x)) :=
  (schedule_eq_reference input).symm.trans (schedule_finite input compressed finite)

private theorem bind_map_none {α β γ : Type} (parsed : Option α) (next : α → Option β)
    (encode : α → β → γ) (x : α) (someX : parsed = some x) (noneNext : next x = none) :
    parsed.bind (fun a => (next a).map (encode a)) = none := by
  rw [someX, Option.bind_some, noneNext, Option.map_none]

/-- Parsing a finite input successfully still rejects if its curve RHS has no square root. -/
theorem finite_input_no_root (input x : FieldElement)
    (compressed : input[0] &&& 0x80 ≠ 0) (finite : input[0] &&& 0x40 = 0)
    (parsed : Crypto.BlsFpFromBytes.reference (input.set 0 (input[0] &&& 0x1f)) = some x)
    (bad : Crypto.BlsFpSqrt.reference (ofLE (rhs x)) = none) :
    reference input = none := by
  exact (finite_input_reference input compressed finite).trans
    (bind_map_none _ (fun a => Crypto.BlsFpSqrt.reference (ofLE (rhs a))) _ x parsed bad)

private theorem bind_map_some {α β γ : Type} (parsed : Option α) (next : α → Option β)
    (encode : α → β → γ) (x : α) (y : β) (someX : parsed = some x) (someY : next x = some y) :
    parsed.bind (fun a => (next a).map (encode a)) = some (encode x y) := by
  rw [someX, Option.bind_some, someY, Option.map_some]

theorem finite_input_success (input x : FieldElement) (root : Nat)
    (compressed : input[0] &&& 0x80 ≠ 0) (finite : input[0] &&& 0x40 = 0)
    (parsed : Crypto.BlsFpFromBytes.reference (input.set 0 (input[0] &&& 0x1f)) = some x)
    (found : Crypto.BlsFpSqrt.reference (ofLE (rhs x)) = some root) :
    reference input = some (finitePoint input x root) :=
  (finite_input_reference input compressed finite).trans
    (bind_map_some _ (fun a => Crypto.BlsFpSqrt.reference (ofLE (rhs a))) (finitePoint input) x root parsed found)

end Crypto.BlsG1Uncompress.RISCV64
