import Proofs.P256Verify.Arithmetic

namespace Crypto.P256.Verify

open EthLib.Cryptography.Secp256r1 (Fn Fp Point)
open EthLib.Cryptography.Secp256r1 (domain)
open Sign (order)
open EthLib.Base.ByteOrder (ofBE)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000
attribute [local irreducible] Point.mul Point.mulAdd Fn.inv quotient doubleProduct

def check (q : PointMul.Point) (e r s : Nat) : Bool :=
  if 0 < r ∧ r < order then
    if 0 < s ∧ s < order then
      let w := inverse s
      let a := quotient (e % order) w
      let b := quotient r w
      doubleProduct a b q % order == r
    else false
  else false

def calls (key : Vector UInt8 65) (hash : Vector UInt8 32) (sig : Vector UInt8 64) : Option Bool :=
  (ECDH.basePoint key).map fun q => check q (ofBE hash.toList)
    (ofBE (sig.toList.take 32)) (ofBE (sig.toList.drop 32))

private theorem compare_x (p : Point) (r : Nat) (hr : 0 < r) :
    (affineX p % order == r) =
      (match p with
      | .infinity => false
      | .affine x _ => x.val % order == r) := by
  cases p with
  | infinity =>
    simp only [affineX,Nat.zero_mod,beq_eq_false_iff_ne]
    omega
  | affine => rfl


theorem check_eq (q : PointMul.Point) (good : PointAdd.validPoint q)
    (nz : PointMul.toGroup q ≠ 0) (e r s : Nat) :
    check q e r s = EthLib.Cryptography.Secp256r1.verify (PointAdd.ethlibPoint q) e r s := by
  have finite : PointAdd.ethlibPoint q ≠ Point.infinity := by
    intro h
    apply nz
    unfold PointMul.toGroup
    rw [h]
    rfl
  have valid : PointAdd.ethlibPoint q ≠ Point.infinity ∧ (PointAdd.ethlibPoint q).isOnCurve = true :=
    ⟨finite,good.1⟩
  unfold check EthLib.Cryptography.Secp256r1.verify EthLib.Cryptography.Ecdsa.Curve.verify
  by_cases hr : 0 < r ∧ r < order
  · rw [if_pos hr, dif_pos hr]
    by_cases hs : 0 < s ∧ s < order
    · rw [if_pos hs, dif_pos hs, if_pos valid]
      let s' : Fn := ⟨s,hs.2⟩
      let r' : Fn := ⟨r,hr.2⟩
      let e' : Fn := Fin.ofNat _ e
      have ha : quotient (e % order) (inverse s) = (e' * s'.inv).val := quotient_eq e' s'
      have hb : quotient r (inverse s) = (r' * s'.inv).val := quotient_eq r' s'
      dsimp only [domain]
      rw [ha,hb,doubleProduct_eq good,compare_x _ r hr.1]
      cases Point.mulAdd (e' * s'.inv) Point.generator (r' * s'.inv) (PointAdd.ethlibPoint q) <;> rfl
    · rw [if_neg hs,dif_neg hs]
  · rw [if_neg hr,dif_neg hr]

theorem calls_eq_reference (key : Vector UInt8 65) (hash : Vector UInt8 32)
    (sig : Vector UInt8 64) : calls key hash sig = reference key hash sig := by
  have peer := ECDH.peer_eq key
  unfold ECDH.peer at peer
  rw [calls,reference,peer]
  cases h : ECDH.basePoint key with
  | none => rfl
  | some q =>
    have valid := ECDH.valid_base h
    exact congrArg some (check_eq q valid.1 valid.2 _ _ _)

end Crypto.P256.Verify
