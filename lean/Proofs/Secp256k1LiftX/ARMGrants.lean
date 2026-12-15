import Proofs.Secp256k1LiftX.ARMFieldInputs

namespace Crypto.Secp256k1.LiftX.ARM64

open Crypto.Secp256k1.PointAdd.ARM64 (fieldRun fieldCode)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

theorem target_field (base : BitVec 64) (i : CallIndex) (op : FieldOp)
    (h : (plan i).op = .field op) :
    base + BitVec.ofNat 64 (targetOffset i) = fieldBase base op := by
  unfold targetOffset
  rw [h]
  cases op
  · exact (linked_multiplier base).symm
  · rfl
  · rfl

end Crypto.Secp256k1.LiftX.ARM64
