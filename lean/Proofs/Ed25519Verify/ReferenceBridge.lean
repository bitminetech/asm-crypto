import Reference.Ed25519VerifyRFC

namespace Crypto.Ed25519.Verify

open Crypto.Reference.Ed25519VerifyRFC
open Crypto.Reference.Ed25519SignRFC (binaryMultiple_eq)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE)
open PointEncode (Encoding prime)
open PointMul (Affine)
open PointDouble (F)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private theorem coordinates (p : Affine) :
    PointDecode.y (encode p) = p.y.val ∧ PointDecode.sign (encode p) = p.x.val % 2 := by
  have hy : p.y.val < 2 ^ 255 :=
    (ZMod.val_lt p.y).trans (by decide +kernel : prime < 2 ^ 255)
  have hbit : p.x.val % 2 < 2 := Nat.mod_lt _ (by decide)
  have hsize : p.y.val + p.x.val % 2 * 2 ^ 255 < 256 ^ 32 := by omega
  simp only [PointDecode.y, PointDecode.sign, encode, PointEncode.encodeAffine,
    ofLE_toLE, Nat.mod_eq_of_lt hsize]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy,
    Nat.add_mul_div_right _ _ (by decide : 0 < 2 ^ 255),
    Nat.div_eq_of_lt hy, zero_add]
  exact ⟨rfl, rfl⟩

theorem decode_encode (point : Affine) : decode (encode point) = some point := by
  obtain ⟨hy, hs⟩ := coordinates point
  have hg : PointDecode.CanonicalPoint (encode point) point.x.val point.y.val := by
    refine ⟨hy.symm, ZMod.val_lt _, ZMod.val_lt _, hs.symm, ?_⟩
    simpa only [ZMod.natCast_zmod_val] using point.onCurve
  have hr := PointDecode.reference_complete hg
  rw [decode, hr]
  change affine (point.x.val : F) (point.y.val : F) = _
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  simp only [affine, point.onCurve, dif_pos]

theorem encode_decode {encoded : Encoding} {point : Affine}
    (h : decode encoded = some point) : encode point = encoded := by
  unfold decode at h
  cases he : PointDecode.reference encoded with
  | none => rw [he] at h; cases h
  | some xy =>
    obtain ⟨x, y⟩ := xy
    obtain ⟨hy, boundY, boundX, hs, curve⟩ := PointDecode.reference_sound he
    rw [he] at h
    change affine (x : F) (y : F) = _ at h
    simp only [affine, curve, dif_pos] at h
    rw [← Option.some.inj h]
    have hbit : PointDecode.sign encoded % 2 = PointDecode.sign encoded :=
      Nat.mod_eq_of_lt (PointDecode.signBound encoded)
    calc
      encode ⟨x, y, curve⟩ =
          PointEncode.encodeAffine (PointDecode.sign encoded) (PointDecode.y encoded) := by
        change PointEncode.encodeAffine (x : F).val (y : F).val = _
        rw [PointDecode.val_cast boundX, PointDecode.val_cast boundY,
          PointEncode.encodeAffine, hs, hy]
        unfold PointEncode.encodeAffine
        rw [hbit]
      _ = encoded := PointDecode.encode_coordinates encoded

theorem encode_eq_iff (encoded : Encoding) (point : Affine) :
    encode point = encoded ↔ decode encoded = some point := by
  exact ⟨fun h => h ▸ decode_encode point, encode_decode⟩

theorem samePoint_eq (p q : Affine) : samePoint p q = true ↔ p = q := by
  simp only [samePoint, decide_eq_true_eq]
  refine ⟨fun ⟨x, y⟩ => Affine.ext ?_ ?_, fun h => h ▸ ⟨rfl, rfl⟩⟩
  · simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : Nat => (n : F)) x
  · simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : Nat => (n : F)) y

private theorem challenge_bound (r a : Encoding) (message : ByteArray) :
    challenge r a message < 2 ^ 256 := by
  exact (Nat.mod_lt _ (by decide +kernel : 0 < ScalarAdd.order)).trans
    (by decide +kernel : ScalarAdd.order < 2 ^ 256)

def compareEncoding (key : Affine) (a : Encoding) (message : ByteArray)
    (r s : Encoding) : Bool :=
  let expected := (ofLE s) • base - (challenge r a message) • key
  decide (encode expected = r)

/-- Comparison of the canonical encoding implements both point decoding and
the uncofactored verification equation, even when the signature's R is invalid. -/
theorem reference_comparison (a : Encoding) (message : ByteArray) (r s : Encoding) :
    reference a message r s =
      match decode a with
      | none => ⟨5, none⟩
      | some key =>
        if ofLE s ≥ ScalarAdd.order then ⟨0, some false⟩
        else ⟨0, some (compareEncoding key a message r s)⟩ := by
  unfold reference
  cases ha : decode a with
  | none => rfl
  | some key =>
    by_cases hs : ofLE s ≥ ScalarAdd.order
    · simp only [hs, if_true]
    · simp only [hs, if_false]
      unfold compareEncoding
      cases hr : decode r with
      | none =>
        refine congrArg (fun valid => Result.mk 0 (some valid)) ?_
        symm
        apply decide_eq_false
        intro he
        rw [encode_eq_iff, hr] at he
        cases he
      | some nonce =>
        refine congrArg (fun valid => Result.mk 0 (some valid)) ?_
        rw [binaryMultiple_eq, binaryMultiple_eq,
          Nat.mod_eq_of_lt (PointMul.input_bound s), Nat.mod_eq_of_lt (challenge_bound r a message)]
        rw [Bool.eq_iff_iff, samePoint_eq, decide_eq_true_eq, encode_eq_iff, hr, Option.some.injEq]
        exact sub_eq_iff_eq_add.symm.trans eq_comm

end Crypto.Ed25519.Verify
