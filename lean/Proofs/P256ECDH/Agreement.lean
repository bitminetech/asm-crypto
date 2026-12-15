import Proofs.P256ECDH.Load

namespace Crypto.P256.ECDH
open EthLib.Cryptography
open EthLib.Cryptography.Secp256r1 (Fp Fn Point Montgomery sec1)
open EthLib.Base.ByteOrder (toBE)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

/-- The loader places canonical homogeneous coordinates in the multiplier's input. -/
def basePoint (v : Vector UInt8 65) : Option PointMul.Point :=
  match peer v with
  | some (.affine x y) => some (lift x y)
  | _ => none

private theorem validated {v : Vector UInt8 65} {p : Point} (h : peer v = some p) :
    p ≠ Point.infinity ∧ p.isOnCurve = true := by
  have sz : (ByteArray.mk v.toArray).size = 65 := v.size_toArray
  unfold peer Secp256r1.Point.decodeUncompressed Secp256r1.Point.decode at h
  rw [if_pos sz] at h
  cases hp : Sec1.decode sec1 (ByteArray.mk v.toArray) with
  | error e => rw [hp] at h; contradiction
  | ok q =>
    rw [hp] at h
    change (Sec1.validatePublicKey Fn.modulus 1 q).toOption = some p at h
    unfold Sec1.validatePublicKey at h
    split at h <;> [contradiction; skip]
    split at h <;> [contradiction; skip]
    split at h <;> [contradiction; skip]
    change some q = some p at h
    cases h
    constructor
    · assumption
    · rename_i _ hc _
      cases ht : p.isOnCurve <;> simp [ht] at hc ⊢

theorem load_eq (v : Vector UInt8 65) :
    PointLoad.reference v = (basePoint v).map PointMul.encode := by
  rw [PointLoad.reference_is_ethlib]
  change (peer v).bind PointLoad.encodeProjective = _
  unfold basePoint
  cases peer v with
  | none => rfl
  | some p =>
    cases p with
    | infinity => rfl
    | affine x y => exact congrArg some (encode_lift x y)

theorem peer_eq (v : Vector UInt8 65) :
    peer v = (basePoint v).map PointAdd.ethlibPoint := by
  unfold basePoint
  cases h : peer v with
  | none => rfl
  | some p =>
    cases p with
    | infinity => exact ((validated h).1 rfl).elim
    | affine x y => exact congrArg some (lift_eq x y).symm

theorem valid_base {v : Vector UInt8 65} {q : PointMul.Point} (h : basePoint v = some q) :
    PointAdd.validPoint q ∧ PointMul.toGroup q ≠ 0 := by
  have hp := peer_eq v
  rw [h,Option.map_some] at hp
  have ⟨finite,on⟩ := validated hp
  refine ⟨⟨on, ?_⟩, ?_⟩
  · intro zero
    apply (finite _).elim
    change PointAffine.ethlibPoint ⟨q.x,q.y,q.z⟩ = Point.infinity
    simp only [PointAffine.ethlibPoint, zero, if_true]
  · intro zero
    have inf : (Point.infinity : Point).isOnCurve = true := rfl
    exact finite ((ShortWeierstrass.Point.toPoint_inj PointMul.embedding on inf).mp zero)

def shared (d : Nat) (q : PointMul.Point) : Vector UInt8 32 :=
  let t := PointMul.reference d q
  toBE 32 (PointAffine.reference ⟨t.x,t.y,t.z⟩).1

private theorem encoding (t : PointMul.Point)
    (hn : PointAdd.ethlibPoint t ≠ Point.infinity) :
    encodeResult (PointAdd.ethlibPoint t) =
    .shared (toBE 32 (PointAffine.reference ⟨t.x,t.y,t.z⟩).1) := by
  rw [PointAffine.reference_eq_ethlibPair]
  change encodeResult (PointAdd.ethlibPoint t) =
    .shared (toBE 32 (PointAffine.ethlibPair (PointAdd.ethlibPoint t)).1)
  cases hq : PointAdd.ethlibPoint t with
  | infinity => exact (hn hq).elim
  | affine => rfl

private theorem nonzero (q : PointMul.Point) (ok : PointAdd.validPoint q)
    (nz : PointMul.toGroup q ≠ 0) (d : Nat) (h : 0 < d ∧ d < Fn.modulus) :
    PointAdd.ethlibPoint (PointMul.reference d q) ≠ Point.infinity := by
    intro same
    have hg : PointMul.toGroup (PointMul.reference d q) = 0 := by
      unfold PointMul.toGroup
      rw [same]
      rfl
    rw [PointMul.toGroup_reference_mod _ _ ok, Nat.mod_eq_of_lt (lt_trans h.2 (by decide +kernel))] at hg
    exact valid_scalar_ne_zero _ nz d h hg

private theorem derive_peer (v : Vector UInt8 65) (q : Point) (d : Nat)
    (hp : peer v = some q) (h : 0 < d ∧ d < Fn.modulus) :
    derive v d = encodeResult (Point.mul ⟨d,h.2⟩ q) := by
  unfold derive
  rw [hp]
  exact dif_pos h

set_option maxHeartbeats 650000 in
theorem accepted {v : Vector UInt8 65} {q : PointMul.Point} (load : basePoint v = some q)
    {d : Nat} (valid : PublicKey.valid d = true) :
    derive v d = .shared (shared d q) := by
  obtain ⟨ok,nz⟩ := valid_base load
  have h := (PublicKey.valid_iff_ethlib d).mp valid
  have he : PointAdd.ethlibPoint (PointMul.reference d q) =
      Point.mul ⟨d,h.2⟩ (PointAdd.ethlibPoint q) :=
    PointMul.reference_eq_ethlib_mul ⟨d,h.2⟩ q ok
  have hp := peer_eq v
  rw [load, Option.map_some] at hp
  exact (derive_peer v _ d hp h).trans ((congrArg encodeResult he.symm).trans
    (encoding (PointMul.reference d q) (nonzero q ok nz d h)))

theorem derive_eq (v : Vector UInt8 65) (d : Nat) :
    derive v d = match basePoint v with
    | none => .invalidPeer
    | some q => if PublicKey.valid d then .shared (shared d q) else .invalidScalar := by
  cases h : basePoint v with
  | none => simp [derive,peer_eq,h]
  | some q =>
    by_cases hd : PublicKey.valid d = true
    · simp [hd,accepted h hd]
    · have no := mt (PublicKey.valid_iff_ethlib d).mpr hd
      simp [derive,peer_eq,h,hd,no]

end Crypto.P256.ECDH
