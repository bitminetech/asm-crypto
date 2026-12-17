import Reference.BlsG2Decode
import Proofs.BlsG2Uncompress.Representation
import EthLib.Base.Proofs.Bytes

set_option autoImplicit false
set_option maxRecDepth 12000
namespace Crypto.BlsG2Decode

open BlsG2Uncompress (Input encodePoint decode_encode)
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls (G2)
open EthLib.Cryptography.Bls.Exports (decodeG2Export readG2)

/-- Both ABI serializations use the same accepted point. -/
theorem export_agrees (bytes : Input) :
    (decodeG2Export (packBytes bytes)).toOption =
      (decoded bytes).map (packBytes ∘ G2.compress) := by
  unfold decodeG2Export readG2 decoded
  rw [EthLib.Base.exactBytes?_packBytes]
  cases hread : G2.uncompress bytes with
  | error _ => simp [hread, EthLib.Exports.toResult, Except.toOption, bind, Except.bind, Except.mapError]
  | ok p =>
    cases h : G2.inSubgroup p <;>
      simp [EthLib.Exports.toResult, hread, h, Except.toOption, Option.filter, bind,
        Except.bind, Except.mapError, pure, Except.pure]

theorem reference_compose (bytes : Input) :
    reference bytes = (BlsG2Uncompress.reference bytes).filter
      (fun p => G2.inSubgroup (BlsG2Double.decode p)) := by
  unfold reference decoded BlsG2Uncompress.reference
  cases (G2.uncompress bytes).toOption with
  | none => rfl
  | some p =>
    cases h : G2.inSubgroup p <;> simp [Option.filter, decode_encode, h]

theorem output_valid {b : Input} {p : BlsG2Neg.Point} (ok : reference b = some p) :
    BlsG2Neg.Valid p := by
  obtain ⟨q, _, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact BlsG2Uncompress.canonical q

#print axioms export_agrees
#print axioms reference_compose
#print axioms output_valid
end Crypto.BlsG2Decode
