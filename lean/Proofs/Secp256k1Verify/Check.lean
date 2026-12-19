import Proofs.Secp256k1Verify.Arithmetic
import Proofs.Secp256k1Verify.MulAddPort

namespace Crypto.Secp256k1.Verify

open EthLib.Cryptography.Secp256k1 (Fn Fp Point)
open EthLib.Cryptography.Secp256k1.Ecdsa (domain isLowS)
open Sign (order)
open EthLib.Base.ByteOrder (ofBE)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000
attribute [local irreducible] Point.mul Point.mulAdd Fn.inv quotient doubleProduct

def check (q : PointMul.Point) (e r s : Nat) : Bool :=
  if 0 < r ∧ r < order then
    if 0 < s ∧ s ≤ order / 2 then
      let w := inverse s
      let a := quotient (e % order) w
      let b := quotient r w
      doubleProduct a b q % order == r
    else false
  else false

def calls (key : Vector UInt8 33) (hash : Vector UInt8 32) (sig : Vector UInt8 64) : Option Bool :=
  (LiftX.lift key).map fun q => check q (ofBE hash.toList)
    (ofBE (sig.toList.take 32)) (ofBE (sig.toList.drop 32))

private theorem positive_ratio (r s : Fn) (hr : 0 < r.val) (hs : 0 < s.val) :
    0 < (r * s.inv).val := by
  have nz (a : Fn) (ha : 0 < a.val) : Fn.toZMod a ≠ 0 := by
    intro eq
    have h := Fn.toZMod.injective (eq.trans (map_zero Fn.toZMod).symm)
    subst a
    exact (Nat.lt_irrefl 0) ha
  apply Nat.pos_of_ne_zero
  intro eq
  have h : r * s.inv = 0 := Fin.ext eq
  have e := congrArg Fn.toZMod h
  rw [map_mul, Fn.toZMod_inv, map_zero] at e
  exact mul_ne_zero (nz r hr) (inv_ne_zero (nz s hs)) e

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

theorem check_eq (x y : Fp) (onQ : (Point.affine x y).isOnCurve = true) (e r s : Nat)
    (combine : ∀ a b : Fn, Point.mulAdd a Point.generator b (.affine x y) =
      Point.mul a Point.generator + Point.mul b (.affine x y)) :
    check (LiftX.project x y) e r s =
      (isLowS s && domain.verify (.affine x y) e r s) := by
  have finite : Point.affine x y ≠ Point.infinity := by intro h; cases h
  have valid : Point.affine x y ≠ Point.infinity ∧ (Point.affine x y).isOnCurve = true :=
    ⟨finite,onQ⟩
  unfold check isLowS EthLib.Cryptography.Ecdsa.Curve.verify
  by_cases hr : 0 < r ∧ r < order
  · rw [if_pos hr, dif_pos hr]
    by_cases hs : 0 < s ∧ s ≤ order / 2
    · have hsn : 0 < s ∧ s < order := ⟨hs.1,by omega⟩
      rw [if_pos hs, dif_pos hsn, if_pos valid, decide_eq_true hs.2, Bool.true_and]
      let s' : Fn := ⟨s,hsn.2⟩
      let r' : Fn := ⟨r,hr.2⟩
      let e' : Fn := Fin.ofNat _ e
      have ha : quotient (e % order) (inverse s) = (e' * s'.inv).val := quotient_eq e' s'
      have hb : quotient r (inverse s) = (r' * s'.inv).val := quotient_eq r' s'
      dsimp only [domain]
      rw [ha,hb,doubleProduct_eq onQ _ _ (positive_ratio r' s' hr.1 hs.1),compare_x _ r hr.1,
        combine]
      cases Point.mul (e' * s'.inv) Point.generator + Point.mul (r' * s'.inv) (.affine x y) <;> rfl
    · rw [if_neg hs]
      by_cases low : s ≤ order / 2
      · have bad : ¬(0 < s ∧ s < order) := fun t => hs ⟨t.1,low⟩
        rw [dif_neg bad,Bool.and_false]
      · rw [decide_eq_false low,Bool.false_and]
  · rw [if_neg hr,dif_neg hr,Bool.and_false]

open EthLib.Cryptography
open EthLib.Cryptography.Secp256k1 (sec1)

private theorem validated {v : Vector UInt8 33} {p : Point} (h : LiftX.peer v = some p) :
    p ≠ Point.infinity ∧ p.isOnCurve = true := by
  unfold LiftX.peer Point.decode at h
  cases hp : Sec1.decode sec1 (ByteArray.mk v.toArray) with
  | error e => rw [hp] at h; contradiction
  | ok q =>
    rw [hp] at h
    change ((Sec1.validatePublicKey Fn.modulus 1 q).mapError Secp256k1.Secp256k1Error.ofSec1).toOption = some p at h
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

theorem calls_of_combine (key : Vector UInt8 33) (hash : Vector UInt8 32)
    (sig : Vector UInt8 64)
    (combine : ∀ a b : Fn, ∀ q : Point, q.isOnCurve = true →
      Point.mulAdd a Point.generator b q = Point.mul a Point.generator + Point.mul b q) :
    calls key hash sig = reference key hash sig := by
  unfold calls LiftX.lift reference
  cases h : Point.decode (ByteArray.mk key.toArray) with
  | error err => simp only [LiftX.peer,h,Except.toOption]; rfl
  | ok q =>
    have hp : LiftX.peer key = some q := by rw [LiftX.peer,h]; rfl
    obtain ⟨nz,onQ⟩ := validated hp
    rw [hp]
    cases q with
    | infinity => contradiction
    | affine x y =>
      exact congrArg some (check_eq x y onQ _ _ _ fun a b => combine a b _ onQ)

theorem calls_eq_reference (key : Vector UInt8 33) (hash : Vector UInt8 32)
    (sig : Vector UInt8 64) : calls key hash sig = reference key hash sig :=
  calls_of_combine key hash sig fun a b _ onQ =>
    Point.mulAdd_eq a b Point.isOnCurve_generator onQ

end Crypto.Secp256k1.Verify
