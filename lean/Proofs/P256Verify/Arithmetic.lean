import Proofs.P256Sign.Arithmetic
import Proofs.P256ECDH.Agreement
import Reference.P256Verify

namespace Crypto.P256.Verify

open EthLib.Cryptography.Secp256r1 (Fn Fp Point Montgomery)
open Crypto.P256.ModMul (referenceValue radix)
open Sign (order R2 product_lt cast_product fermat lifted scaled unit)
open EthLib.Cryptography
set_option maxRecDepth 24000
set_option maxHeartbeats 310000

def inverse (s : Nat) :=
  Crypto.P256.ModPow.referenceValue order (referenceValue order s R2) (order - 2)

def quotient (x w : Nat) :=
  let mul := referenceValue order
  mul (mul (mul x R2) w) 1

attribute [local irreducible] referenceValue Fn.inv Point.mul Point.mulAdd

theorem inverse_cast (s : Fn) :
    (inverse s.val : ZMod order) = (s.val : ZMod order)⁻¹ * radix := by
  unfold inverse
  rw [Crypto.P256.ModPow.referenceValue,Crypto.P256.ModPow.encodeMont,ZMod.natCast_mod,
    Nat.cast_mul,Nat.cast_pow,Crypto.P256.ModPow.decodeMont,cast_product,lifted,Nat.cast_one,
    mul_one,mul_assoc (s.val : ZMod order),unit,mul_one,fermat]

theorem quotient_eq (x s : Fn) :
    quotient x.val (inverse s.val) = (x * s.inv).val := by
  have cast (y : Fn) : (y.val : ZMod order) = Fn.toZMod y :=
    ZMod.natCast_zmod_val (Fn.toZMod y)
  have eq : (quotient x.val (inverse s.val) : ZMod order) =
      Fn.toZMod (x * s.inv) := by
    unfold quotient
    dsimp only
    rw [cast_product,Nat.cast_one,mul_one,cast_product,lifted,inverse_cast,scaled,mul_assoc,unit,mul_one,
      map_mul,Fn.toZMod_inv,cast x,cast s]
  have h := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt (show quotient x.val (inverse s.val) < order from product_lt _ _)] at h
  exact h

def coord (p : PointMul.Point) := (PointAffine.reference ⟨p.x,p.y,p.z⟩).1

def affineX : Point → Nat
  | .infinity => 0
  | .affine x _ => x.val

def doubleProduct (a b : Nat) (q : PointMul.Point) :=
  coord (PointAdd.reference (PointMul.reference a PublicKey.generator) (PointMul.reference b q))


private theorem read_mont : Jacobian.Coords.Embedding Montgomery.toFin :=
  ⟨Montgomery.toFin_zero,Montgomery.toFin_one,Montgomery.toFin_add,Montgomery.toFin_sub,
    Montgomery.toFin_mul,Montgomery.toFin_injective⟩

private theorem bound (k : Fn) : k.val < 2^256 := Nat.lt_trans k.isLt (by decide +kernel)

theorem mulAdd_jacobian (k : Fn) (p : Point) (l : Fn) (q : Point) :
    Point.mulAdd k p l q = ShortWeierstrass.Point.ofJacobian
      (Jacobian.mulAdd Secp256r1.a 256 k.val (ShortWeierstrass.Point.toJacobian p)
        l.val (ShortWeierstrass.Point.toJacobian q)) := by
  let r := (ShortWeierstrass.Point.toJacobian p).toCoords
  let s := (ShortWeierstrass.Point.toJacobian q).toCoords
  have back (x : Jacobian.Coords Fp) : (x.map Montgomery.ofFin).map Montgomery.toFin = x := by
    simp only [Jacobian.Coords.map,Montgomery.toFin_ofFin]
  rw [Point.mulAdd]
  simp only [Word64.Raw.bit_eq_testBit,Word64.rawOfNat_val _ (bound k),Word64.rawOfNat_val _ (bound l)]
  change ShortWeierstrass.Point.ofCoords Montgomery.inv Montgomery.toFin
    (Jacobian.Coords.mulAdd Point.aMontgomery 256 k.val (r.map Montgomery.ofFin)
       l.val (s.map Montgomery.ofFin)) = _
  rw [ShortWeierstrass.Point.ofCoords_map read_mont Montgomery.toFin_inv,
    Jacobian.Coords.map_mulAdd read_mont,back,back,Point.aMontgomery,Montgomery.toFin_ofFin]
  rfl

private theorem toZ_eq (x : Fp) : Jacobian.toZ x = Fp.toZMod x :=
  ZMod.natCast_zmod_val (Fp.toZMod x)


attribute [local irreducible] PointMul.reference PointAdd.reference
  Jacobian.mulAdd ShortWeierstrass.Point.ofJacobian

private theorem joint (p q : Point) (hp : p.isOnCurve = true) (hq : q.isOnCurve = true) (k l : Fn) :
    (Point.mulAdd k p l q).isOnCurve = true ∧
    ShortWeierstrass.Point.toPoint _ _ Fp.toZMod (Point.mulAdd k p l q) =
      k.val • ShortWeierstrass.Point.toPoint (Fp.toZMod Secp256r1.a) (Fp.toZMod Secp256r1.b) Fp.toZMod p +
      l.val • ShortWeierstrass.Point.toPoint (Fp.toZMod Secp256r1.a) (Fp.toZMod Secp256r1.b) Fp.toZMod q := by
  have a := ShortWeierstrass.Point.toJacobian_spec PointMul.embedding toZ_eq
    hp
  have b := ShortWeierstrass.Point.toJacobian_spec PointMul.embedding toZ_eq
    hq
  have h2 : (2 : ZMod Fp.modulus) ≠ 0 := by decide +kernel
  have ha := toZ_eq Secp256r1.a
  have repr := ShortWeierstrass.Point.ofJacobian_spec PointMul.embedding toZ_eq
    (Jacobian.onCurve_mulAdd ha h2 256 k.val l.val a.1 b.1)
  rw [mulAdd_jacobian]
  refine ⟨repr.1,?_⟩
  exact repr.2.trans ((Jacobian.toPoint_mulAdd ha h2 256 k.val l.val a.1 b.1 (bound k) (bound l)).trans
    (by rw [a.2,b.2]))

private theorem combine (p q : PointMul.Point) (hp : PointAdd.validPoint p)
    (hq : PointAdd.validPoint q) (k l : Fn) :
    PointAdd.ethlibPoint (PointAdd.reference (PointMul.reference k.val p)
      (PointMul.reference l.val q)) =
      Point.mulAdd k (PointAdd.ethlibPoint p) l (PointAdd.ethlibPoint q) := by
  have hl := PointMul.reference_preserves_valid k.val p hp
  have hr := PointMul.reference_preserves_valid l.val q hq
  have sum := PointMul.add_preserves_valid _ _ hl hr
  have h := joint (PointAdd.ethlibPoint p) (PointAdd.ethlibPoint q) hp.1 hq.1 k l
  have group : PointMul.toGroup (PointAdd.reference (PointMul.reference k.val p)
      (PointMul.reference l.val q)) = k.val • PointMul.toGroup p + l.val • PointMul.toGroup q := by
    rw [PointMul.toGroup_add _ _ hl hr,PointMul.toGroup_reference_mod _ _ hp,
      PointMul.toGroup_reference_mod _ _ hq,Nat.mod_eq_of_lt (bound k),Nat.mod_eq_of_lt (bound l)]
  apply (ShortWeierstrass.Point.toPoint_inj PointMul.embedding ?_ h.1).mp
  · exact group.trans h.2.symm
  · exact sum.1

private theorem coord_eq (p : PointMul.Point) : coord p = affineX (PointAdd.ethlibPoint p) := by
  rw [coord,PointAffine.reference_eq_ethlibPair]
  have first (r : Point) : (PointAffine.ethlibPair r).1 = affineX r := by cases r <;> rfl
  rw [first,PointAdd.ethlibPoint,PointDouble.ethlibPoint,PointDouble.affineInput,PointAdd.doublePoint]

theorem doubleProduct_eq {q : PointMul.Point} (hq : PointAdd.validPoint q) (k l : Fn) :
    doubleProduct k.val l.val q =
      affineX (Point.mulAdd k Point.generator l (PointAdd.ethlibPoint q)) := by
  rw [doubleProduct,coord_eq,combine _ _ PublicKey.generator_valid hq,PublicKey.generator_eq_ethlib]

end Crypto.P256.Verify
