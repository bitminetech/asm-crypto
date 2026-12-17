import Proofs.BlsG2Uncompress.Parser
import Proofs.BlsG2Uncompress.SquareRoot
import Proofs.BlsG2Uncompress.Representation
import Proofs.BlsG2Double.Curve

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2500000
namespace Crypto.BlsG2Uncompress

open BlsG2Double (onCurve decode)
open EthLib.Cryptography.Bls (BlsError Fp Fp2 G2)

theorem selected_onCurve {head : UInt8} {x : Fp2} {p : G2} {root : Option Fp2}
    (choice : select head x root = .ok p)
    (correct : ∀ y, root = some y → y * y = equation x) :
    onCurve p := by
  cases root with
  | none => cases choice
  | some y =>
    have square := correct y rfl
    cases choice
    apply Or.inr
    change (if (Fp2.signBit y = true) = (head &&& 0x20 ≠ 0) then y else -y)^2 =
      x ^ 3 + G2.bTwist * Fp2.one ^ 6
    rw [Fp2.one_eq_one, one_pow, mul_one, pow_succ x 2, pow_two x]
    split
    · rw [pow_two]
      exact square
    · rw [Even.neg_pow (by decide : Even 2), pow_two]
      exact square

theorem parsed_onCurve {head : UInt8} {hi lo : Except BlsError Fp} {p : G2}
    (ok : parsePair head hi lo = .ok p) : onCurve p := by
  cases hi with
  | error _ => cases ok
  | ok c1 =>
    cases lo with
    | error _ => cases ok
    | ok c0 =>
      let x : Fp2 := ⟨c0,c1⟩
      change select head x (EthLib.Cryptography.Fp2.sqrt (equation x)) = .ok p at ok
      exact selected_onCurve ok (fun _ h => sqrt_square h)

theorem uncompress_onCurve {b : Input} {p : G2} (ok : G2.uncompress b = .ok p) :
    onCurve p := by
  rw [uncompress_eq] at ok
  unfold checkFlags at ok
  split at ok
  · cases ok
  split at ok
  · split at ok
    · cases ok
    · cases ok
      exact Or.inl rfl
  · exact parsed_onCurve ok

theorem output_onCurve {b : Input} {p : BlsG2Neg.Point} (ok : reference b = some p) :
    onCurve (decode p) := by
  obtain ⟨q, parsed, rfl⟩ := Option.map_eq_some_iff.mp ok
  rw [decode_encode]
  cases h : G2.uncompress b with
  | error _ => rw [h] at parsed; cases parsed
  | ok point =>
    rw [h] at parsed
    cases parsed
    exact uncompress_onCurve h

#print axioms uncompress_onCurve
#print axioms output_onCurve
end Crypto.BlsG2Uncompress
