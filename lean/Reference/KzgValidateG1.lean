import Reference.BlsKeyValidatePoint
import EthLib.Cryptography.Kzg.Core

namespace Crypto.KzgValidateG1

open BlsFpNeg (FieldElement)
open BlsG1Neg (Point)
open BlsG1Uncompress (encodePoint)
open EthLib.Cryptography.Bls (Fp G1)
open EthLib.Cryptography.Kzg (validateKzgG1Point)
open EthLib.Cryptography.Kzg.Constants (G1_POINT_AT_INFINITY)

/-- Return the pinned KZG point in the core Jacobian Montgomery layout. -/
def reference (bytes : FieldElement) : Option Point :=
  (validateKzgG1Point bytes).toOption.map encodePoint

def status (bytes : FieldElement) : BitVec 64 :=
  if (reference bytes).isSome then 0 else 5

theorem reference_infinity {bytes : FieldElement}
    (h : bytes = G1_POINT_AT_INFINITY) :
    reference bytes = some (encodePoint (G1.zero : G1 Fp)) := by
  simp [reference, validateKzgG1Point, h, Except.toOption]

theorem reference_other {bytes : FieldElement} (h : bytes ≠ G1_POINT_AT_INFINITY) :
    reference bytes = BlsKeyValidatePoint.reference bytes := by
  unfold reference validateKzgG1Point BlsKeyValidatePoint.reference
  simp only [beq_iff_eq, if_neg h]
  cases G1.keyValidatePoint bytes <;> rfl

end Crypto.KzgValidateG1
