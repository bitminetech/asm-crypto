import Reference.BlsKeyValidatePoint

namespace Crypto.BlsKeyValidate

open BlsFpNeg (FieldElement)
open EthLib.Cryptography.Bls (G1)

/-- The public ABI writes an unsigned 64-bit Boolean. -/
def reference (bytes : FieldElement) : BitVec 64 :=
  if (G1.keyValidate bytes).toOption.isSome then 1 else 0

theorem of_point_status (bytes : FieldElement) :
    reference bytes = if BlsKeyValidatePoint.status bytes = 0 then 1 else 0 := by
  unfold reference BlsKeyValidatePoint.status BlsKeyValidatePoint.reference G1.keyValidate
  cases G1.keyValidatePoint bytes <;> rfl

end Crypto.BlsKeyValidate
