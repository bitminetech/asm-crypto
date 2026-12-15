import Proofs.P256ECDH.Order
import Reference.P256ECDH
import Reference.P256PointLoadEthLib

namespace Crypto.P256.ECDH
open EthLib
open EthLib.Cryptography
open EthLib.Cryptography.Secp256r1 (Fp Fn Point Montgomery)
open EthLib.Base.ByteOrder (toLE)

set_option maxRecDepth 16000
set_option maxHeartbeats 4500000

def lift (x y : Fp) : PointMul.Point :=
  ⟨Montgomery.ofFin x, Montgomery.ofFin y, Montgomery.ofFin 1⟩

theorem lift_eq (x y : Fp) : PointAdd.ethlibPoint (lift x y) = .affine x y := by
  change PointAffine.ethlibPoint ⟨Montgomery.ofFin x, Montgomery.ofFin y, Montgomery.ofFin 1⟩ = _
  have ho : Fp.inv 1 = 1 := by decide +kernel
  simp [PointAffine.ethlibPoint, Montgomery.toFin_ofFin, ho]
  decide +kernel

private theorem encode_fe (x : Fp) :
    PointLoad.fieldBytes x.val = toLE 32 (Montgomery.ofFin x).raw.val := by
  have hx : (Montgomery.ofFin x).raw.val =
      Cryptography.Montgomery.Limbs.val (Montgomery.toMont (Montgomery.ofFin x)).limbs :=
    (Word64.Montgomery.toMont_val _).symm
  rw [Montgomery.toMont_ofFin] at hx
  have hc := Cryptography.Montgomery.Internal.limbs_cast
    (Cryptography.Montgomery.ofFin x : Montgomery.Shared)
  rw [Cryptography.Montgomery.toZMod_ofFin] at hc
  have eq := congrArg ZMod.val hc
  rw [ZMod.val_natCast_of_lt (Cryptography.Montgomery.ofFin x : Montgomery.Shared).lt] at eq
  rw [hx,eq]
  unfold PointLoad.fieldBytes
  apply congrArg (toLE 32)
  change _ = ((x.val : ZMod Fp.modulus) * ((2^256 : Nat) : ZMod Fp.modulus)).val
  rw [← Nat.cast_mul,ZMod.val_natCast]
  rfl

theorem encode_lift (x y : Fp) :
    PointLoad.fieldBytes x.val ++ PointLoad.fieldBytes y.val ++ PointLoad.fieldBytes 1 =
      PointMul.encode (lift x y) := by
  have one : PointLoad.fieldBytes 1 = toLE 32 (Montgomery.ofFin 1).raw.val := encode_fe 1
  rw [encode_fe x,encode_fe y,one]
  rfl

end Crypto.P256.ECDH
