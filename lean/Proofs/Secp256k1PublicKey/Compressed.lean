import Proofs.Secp256k1PublicKey.FieldView

namespace Crypto.Secp256k1.PublicKey

open EthLib.Cryptography.Secp256k1 (Fp Point)
open Crypto.Secp256k1.PointAdd (Montgomery field)
open EthLib.Base.ByteOrder (toBE)

private theorem quotient (x z : Montgomery) (a : Fp) (hz : v z ≠ 0)
    (h : v x = Fp.toZMod a * v z) :
    field x * EthLib.Cryptography.Fin.inverse (field z) = a := by
  apply Fp.toZMod.injective
  rw [map_mul, ← Fp.inv_eq_inverse, Fp.toZMod_inv, ← div_eq_mul_inv]
  rw [← mul_div_mul_right _ _ scale_ne]
  exact (div_eq_iff hz).mpr h

theorem affine_reference {q : PointMul.Point} {x y : Fp} (rep : Rep q (.affine x y)) :
    PointAffine.reference ⟨q.x, q.y, q.z⟩ = (x.val, y.val) := by
  obtain ⟨z, a, b⟩ := rep
  exact Prod.ext (congrArg Fin.val (quotient _ _ _ z a)) (congrArg Fin.val (quotient _ _ _ z b))

theorem encode_eq_ethlib (x y : Fp) :
    ByteArray.mk (encode (x.val, y.val)).toArray = (Point.affine x y).encodeCompressed := by
  change ByteArray.mk (((#v[UInt8.ofNat (2 + y.val % 2)] : Vector UInt8 1) ++ toBE 32 x.val).toArray) =
    (ByteArray.mk #[if y.val % 2 = 0 then 2 else 3] ++ ByteArray.mk (toBE 32 x.val).toArray)
  apply ByteArray.ext
  simp only [Vector.toArray_append, ByteArray.data_append]
  rcases (by omega : y.val % 2 = 0 ∨ y.val % 2 = 1) with h|h <;> rw [h] <;> rfl

end Crypto.Secp256k1.PublicKey
