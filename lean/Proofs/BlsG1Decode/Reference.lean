import Reference.BlsG1Decode
import Reference.BlsG1InSubgroup
import Proofs.BlsG1Uncompress.ReferenceAgreement
import Proofs.BlsG1Double.Curve
import EthLib.Base.Proofs.Bytes

set_option maxRecDepth 10000

namespace Crypto.BlsG1Decode

open BlsFpNeg (FieldElement)
open BlsG1Double (decode onCurve)
open BlsG1Uncompress (encodePoint field_value field_canonical)
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls (BlsError Fp G1)
open EthLib.Cryptography.Bls.Exports (decodeG1Export readG1)
open scoped EthLib.Cryptography.Bls.Fp

/-- The upstream C export serializes the same accepted point as the native ABI. -/
theorem export_agrees (bytes : FieldElement) :
    (decodeG1Export (packBytes bytes)).toOption =
      (decoded bytes).map (packBytes ∘ G1.compress) := by
  unfold decodeG1Export readG1 decoded
  rw [EthLib.Base.exactBytes?_packBytes]
  cases hread : G1.uncompress bytes with
  | error _ => simp [hread, EthLib.Exports.toResult, Except.toOption, bind, Except.bind, Except.mapError]
  | ok p =>
    cases h : G1.inSubgroup p <;>
      simp [EthLib.Exports.toResult, hread, h, Except.toOption, Option.filter, bind, Except.bind, Except.mapError, pure, Except.pure]

theorem decode_encode (p : G1 Fp) : decode (encodePoint p) = p := by
  rcases p with ⟨x, y, z⟩
  unfold decode encodePoint
  dsimp only
  have coordinate (a : Fp) :
      EthLib.Base.ByteOrder.ofLE (EthLib.Base.ByteOrder.toLE 48 (BlsFp6Mul.fromFp a)) =
        BlsFp6Mul.fromFp a := field_value a
  simp only [coordinate, BlsFp2Sqrt.roundtrip]

theorem canonical (p : G1 Fp) : BlsG1Neg.Valid (encodePoint p) :=
  ⟨field_canonical p.x, field_canonical p.y, field_canonical p.z⟩

/-- The specification is the checked native callee pipeline. -/
theorem reference_compose (bytes : FieldElement) :
    reference bytes =
      (BlsG1Uncompress.reference bytes).filter BlsG1InSubgroup.reference := by
  unfold reference decoded BlsG1Uncompress.reference
  cases G1.uncompress bytes with
  | error _ => rfl
  | ok p =>
    simp only [Except.toOption, Option.map_some, Option.filter_some,
      BlsG1InSubgroup.reference, decode_encode]
    cases G1.inSubgroup p <;> rfl

private theorem sqrt_square {a y : Fp} (root : Fp.sqrt a = .ok y) : y * y = a := by
  simp only [Fp.sqrt] at root
  split at root
  · cases root
    exact Fp.beq_iff.mp (by assumption)
  · contradiction

private theorem root_onCurve (x : Fp) (sign : Prop) [Decidable sign] (p : G1 Fp)
    (result : Except BlsError Fp)
    (sound : ∀ y, result = .ok y → y * y = x * x * x + Fp.ofNat 4)
    (ok : BlsG1Uncompress.rootSpec x sign result = .ok p) :
    onCurve p := by
  cases result with
  | error _ => cases ok
  | ok y =>
    have square := sound y rfl
    simp only [BlsG1Uncompress.rootSpec] at ok
    injection ok with point
    subst p
    apply Or.inr
    change (if (y.signBit = true) = sign then y else -y) ^ 2 =
      x ^ 3 + (4 : Fp) * Fp.one ^ 6
    have one : Fp.one = (1 : Fp) := rfl
    have four : Fp.ofNat 4 = (4 : Fp) := rfl
    rw [one, one_pow, mul_one]
    rw [four, ← pow_two y] at square
    have cube : x ^ 3 = x * x * x := (pow_succ x 2).trans (congrArg (· * x) (pow_two x))
    rw [cube]
    split <;> simpa only [neg_pow, Even.neg_pow (by decide : Even 2)] using square

theorem uncompress_onCurve {bytes : FieldElement} {p : G1 Fp}
    (ok : G1.uncompress bytes = .ok p) : onCurve p := by
  rw [BlsG1Uncompress.spec_encoding_eq] at ok
  unfold BlsG1Uncompress.parsedSpec at ok
  simp only [BlsG1Uncompress.specEncoding] at ok
  split at ok
  · cases ok
  split at ok
  · split at ok
    · cases ok
    · cases ok
      exact Or.inl rfl
  · unfold BlsG1Uncompress.finiteSpec BlsG1Uncompress.parseThen at ok
    split at ok
    · cases ok
    · exact root_onCurve _ (bytes[0] &&& 0x20 ≠ 0) p _ (fun _ h => sqrt_square h) ok

theorem uncompress_point_valid {bytes : FieldElement} {p : BlsG1Neg.Point}
    (ok : BlsG1Uncompress.reference bytes = some p) :
    BlsG1Neg.Valid p ∧ onCurve (decode p) := by
  unfold BlsG1Uncompress.reference at ok
  cases h : G1.uncompress bytes with
  | error _ => simp [h, Except.toOption] at ok
  | ok q =>
    simp only [h, Except.toOption, Option.map_some] at ok
    injection ok with encoded
    subst p
    rw [decode_encode]
    exact ⟨canonical q, uncompress_onCurve h⟩

end Crypto.BlsG1Decode
