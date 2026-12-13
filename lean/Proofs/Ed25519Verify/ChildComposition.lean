import Proofs.Ed25519Verify.ReferenceBridge
import Proofs.Ed25519Sign.ReferenceBridge
import Reference.Ed25519SubRFC

namespace Crypto.Ed25519.Verify

open Crypto.Reference.Ed25519VerifyRFC
open EthLib.Base.ByteOrder (ofLE)
open PointEncode (Encoding PointBytes coordinate residue WellFormed)
open PointDouble (F fromBytes)
open PointMul (Affine normalize)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem decode_result {a : Encoding} {x y : Nat} {bytes : PointBytes}
    (decoded : PointDecode.reference a = some (x, y))
    (represented : PointDecode.Represents x y bytes) :
    ∃ (key : Affine) (valid : WellFormed bytes),
      decode a = some key ∧ normalize bytes valid = key := by
  have onCurve := (PointDecode.reference_sound decoded).2.2.2.2
  let key : Affine := ⟨x, y, onCurve⟩
  obtain ⟨hx, hy, hz, ht⟩ := represented
  have fields : fromBytes bytes = ⟨x, y, 1, (x : F) * (y : F)⟩ := by
    unfold fromBytes
    simp only [residue, hx, hy, hz, ZMod.natCast_mod, Nat.cast_one]
    rw [show (ofLE (coordinate bytes 3) : F) = (residue bytes 3 : F) from
      (ZMod.natCast_mod _ _).symm, ht, PointDecode.cast_reduce, Nat.cast_mul]
  have wellFormed : (fromBytes bytes).WellFormed := by
    rw [fields]
    simpa [PointDouble.Extended.WellFormed, PointDouble.Extended.affine] using onCurve
  refine ⟨key, (PointDouble.formed_iff bytes).2 wellFormed, ?_, ?_⟩
  · rw [decode, decoded]
    change affine (x : F) (y : F) = _
    simp only [affine, onCurve, dif_pos, key]
  · apply Affine.ext
    · change (fromBytes bytes).affine.1 = (x : F)
      simp [fields, PointDouble.Extended.affine]
    · change (fromBytes bytes).affine.2 = (y : F)
      simp [fields, PointDouble.Extended.affine]

theorem decode_rejected {a : Encoding} (h : PointDecode.reference a = none) :
    decode a = none := by
  simp only [decode, h, Option.bind_none]

private theorem subtraction_from_zero (zero operand : Encoding) (hz : ofLE zero = 0) :
    (ofLE (Sub.reference zero operand) : F) = -(ofLE operand : F) := by
  have h := congrArg (fun n : Nat => (n : F)) (Sub.reference_rfc zero operand)
  simp only [Sub.rfcDifference, hz, zero_add] at h
  change ((ofLE (Sub.reference zero operand) % PointEncode.prime : Nat) : F) =
    (PointDecode.neg (ofLE operand % PointEncode.prime) : F) at h
  rw [ZMod.natCast_mod, PointDecode.cast_neg (show ofLE operand % PointEncode.prime < PointEncode.prime from
      PointDecode.reduce_lt (ofLE operand)),
    ZMod.natCast_mod] at h
  exact h

/-- The two linked field subtractions change X and T, giving the affine inverse. -/
theorem negation_result (p q : PointBytes) (zero : Encoding) (hp : WellFormed p)
    (hz : ofLE zero = 0)
    (x : coordinate q 0 = Sub.reference zero (coordinate p 0))
    (y : coordinate q 1 = coordinate p 1)
    (z : coordinate q 2 = coordinate p 2)
    (t : coordinate q 3 = Sub.reference zero (coordinate p 3)) :
    ∃ hq : WellFormed q, normalize q hq = -normalize p hp := by
  let p' := fromBytes p
  have fields : fromBytes q = ⟨-p'.x, p'.y, p'.z, -p'.t⟩ := by
    simp only [fromBytes, p', residue, ZMod.natCast_mod, x, y, z, t,
      subtraction_from_zero _ _ hz]
  have hp' := (PointDouble.formed_iff p).1 hp
  obtain ⟨nz, curve, relation⟩ := hp'
  have hq' : (fromBytes q).WellFormed := by
    rw [fields]
    refine ⟨nz, ?_, ?_⟩
    · simpa only [PointDouble.Extended.affine, neg_div, PointDouble.OnCurve,
        neg_sq] using curve
    · change -p'.x * p'.y = p'.z * -p'.t
      rw [neg_mul, mul_neg, relation]
  refine ⟨(PointDouble.formed_iff q).2 hq', Affine.ext ?_ ?_⟩
  · change (fromBytes q).affine.1 = -(fromBytes p).affine.1
    simp only [fields, PointDouble.Extended.affine, neg_div, p']
  · change (fromBytes q).affine.2 = (fromBytes p).affine.2
    simp only [fields, PointDouble.Extended.affine, p']

attribute [local irreducible] PointEncode.affine PointMul.normalize PointDouble.fromBytes

private theorem affine_value (point : PointEncode.PointBytes) (valid : PointEncode.WellFormed point) :
    PointEncode.affine point = ((PointMul.normalize point valid).x.val,
      (PointMul.normalize point valid).y.val) := by
  have formed : (PointDouble.fromBytes point).WellFormed := (PointDouble.formed_iff point).mp valid
  have cast := PointDouble.cast_affine point formed.1
  let xy := PointEncode.affine point
  have fits (i : Fin 4) : PointEncode.residue point i *
        (PointEncode.residue point 2 ^ (PointEncode.prime - 2) % PointEncode.prime) % PointEncode.prime < PointEncode.prime :=
    Nat.mod_lt _ (by decide)
  have hx : xy.1 < PointEncode.prime := by unfold xy PointEncode.affine; exact fits 0
  have hy : xy.2 < PointEncode.prime := by unfold xy PointEncode.affine; exact fits 1
  have xeq : (xy.1 : PointDouble.F).val = ((PointDouble.fromBytes point).affine.1).val :=
    congrArg (fun q : PointDouble.F × PointDouble.F => q.1.val) cast
  have yeq : (xy.2 : PointDouble.F).val = ((PointDouble.fromBytes point).affine.2).val :=
    congrArg (fun q : PointDouble.F × PointDouble.F => q.2.val) cast
  unfold PointMul.normalize
  change xy = (((PointDouble.fromBytes point).affine.1).val, ((PointDouble.fromBytes point).affine.2).val)
  exact Prod.ext ((ZMod.val_natCast_of_lt hx).symm.trans xeq)
    ((ZMod.val_natCast_of_lt hy).symm.trans yeq)

theorem point_encoding (bytes : PointBytes) (good : WellFormed bytes) :
    PointEncode.reference bytes = (0, encode (normalize bytes good)) := by
  rw [PointEncode.reference, affine_value bytes good]
  rfl

open Crypto.Reference in
/-- Compose the decoded A, RFC digest, scalar reduction, two products, two
field subtractions, point addition and point encoding. Each hypothesis is a
callee value relation or a local copy, discharged by the machine pipeline. -/
theorem accepted_composition (a r s : Encoding) (message : ByteArray)
    (decoded : Affine) (aPoint p₁ p₂ pneg sum : PointBytes)
    (aGood : WellFormed aPoint) (digest : Vector UInt8 64)
    (k zero : Encoding)
    (key : decode a = some decoded) (ad : normalize aPoint aGood = decoded)
    (small : ofLE s < ScalarAdd.order)
    (hash : digest = (Ed25519HashRFC.reference ⟨(r ++ a).toArray⟩ message).2)
    (reduce : k = ScalarReduce.reference digest)
    (mul₁ : PointMul.Result s PublicKey.basePointBytes p₁ PublicKey.basePointBytes_formed)
    (mul₂ : PointMul.Result k aPoint p₂ aGood)
    (zeroValue : ofLE zero = 0)
    (x : coordinate pneg 0 = Sub.reference zero (coordinate p₂ 0))
    (y : coordinate pneg 1 = coordinate p₂ 1)
    (z : coordinate pneg 2 = coordinate p₂ 2)
    (t : coordinate pneg 3 = Sub.reference zero (coordinate p₂ 3))
    (add : (PointEncode.fields sum).point =
      PublicKey.add (PointEncode.fields p₁).point (PointEncode.fields pneg).point) :
    reference a message r s = ⟨0, some (decide ((PointEncode.reference sum).2 = r))⟩ := by
  obtain ⟨g₁, v₁⟩ := mul₁
  obtain ⟨g₂, v₂⟩ := mul₂
  obtain ⟨gneg, vneg⟩ := negation_result p₂ pneg zero g₂ zeroValue x y z t
  obtain ⟨gsum, v⟩ := PointAdd.layout_result g₁ gneg add
  have vsum : normalize sum gsum = normalize p₁ g₁ + normalize pneg gneg :=
    by unfold PointMul.normalize; exact Affine.ext (congrArg Prod.fst v) (congrArg Prod.snd v)
  have vk : ofLE k = challenge r a message := by
    rw [reduce, Sign.reduced_hash, hash, challenge]
  rw [reference_comparison, key]
  change (if ofLE s ≥ ScalarAdd.order then ⟨0, some false⟩
    else ⟨0, some (compareEncoding decoded a message r s)⟩ : Result) = _
  rw [if_neg (Nat.not_le_of_lt small), compareEncoding, point_encoding sum gsum,
    vsum, v₁, vneg, v₂]
  simp only [PointMul.reference, ad, vk, base, sub_eq_add_neg]

end Crypto.Ed25519.Verify
