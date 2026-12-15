import Reference.Secp256k1ECDH
import Proofs.Secp256k1ECDH.Order
import Proofs.Secp256k1PublicKey.Scalar
import Proofs.Secp256k1Decompress.Arithmetic

namespace Crypto.Secp256k1.ECDH

open EthLib.Cryptography
open EthLib.Cryptography.Secp256k1 (Fp Fn Point sec1 valid_scalar_ne_zero)
open Crypto.Secp256k1.PublicKey (Rep order infinity_rep add_rep double_rep affine_reference)
set_option maxRecDepth 20000
set_option maxHeartbeats 3200000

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

private theorem prefix_step (n k : Nat) :
    k / 2^n = k / 2^(n+1) + k / 2^(n+1) + (if k.testBit n then 1 else 0) := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.testBit_eq_decide_div_mod_eq]
  split <;> simp_all only [decide_eq_true_eq] <;> omega


section
variable {x y : Fp}

private theorem finite (onQ : (Point.affine x y).isOnCurve = true) :
    (Point.affine x y).toPoint ≠ 0 :=
  fun h => by cases (Point.toPoint_eq_zero onQ).mp h

theorem run_rep (onQ : (Point.affine x y).isOnCurve = true) (k : Nat) (hk : k < order) (n : Nat) (p : PointMul.Point) (a : Point)
    (rep : Rep p a) (onCurve : a.isOnCurve = true)
    (accum : a.toPoint = (k / 2^n) • (Point.affine x y).toPoint) :
    ∃ r : Point, Rep (PointMul.run k (LiftX.project x y) n p) r ∧ r.isOnCurve = true ∧
      r.toPoint = k • (Point.affine x y).toPoint := by
  induction n generalizing p a with
  | zero => exact ⟨a, rep, onCurve, by simpa using accum⟩
  | succ n ih =>
    have hd := double_rep rep onCurve
    have onD := Point.isOnCurve_add onCurve onCurve
    have d := Point.toPoint_add onCurve onCurve
    rw [accum] at d
    have step := prefix_step n k
    rw [PointMul.run, PointMul.round]
    split
    · rename_i bit
      rw [if_pos bit] at step
      have sum : (a + a + (Point.affine x y)).toPoint = (k / 2^n) • (Point.affine x y).toPoint := by
        rw [Point.toPoint_add onD onQ, d, step, add_nsmul, add_nsmul, one_nsmul]
      have nz : a + a + (Point.affine x y) ≠ Point.infinity := by
        intro bad
        rw [bad, Point.toPoint_infinity] at sum
        exact valid_scalar_ne_zero _ (finite onQ) (k / 2^n)
          ⟨by rw [step]; exact Nat.succ_pos _,lt_of_le_of_lt (Nat.div_le_self k _) hk⟩ sum.symm
      exact ih _ _ (add_rep hd (Decompress.project_rep x y) onD onQ nz)
        (Point.isOnCurve_add onD onQ) sum
    · rename_i bit
      rw [if_neg bit, Nat.add_zero] at step
      exact ih _ _ hd onD (by rw [step, add_nsmul, d])

theorem scalar_rep (onQ : (Point.affine x y).isOnCurve = true) (k : Fn) :
    Rep (PointMul.reference k.val (LiftX.project x y)) (Point.mul k (Point.affine x y)) := by
  have start : Point.infinity.toPoint = (k.val / 2^256) • (Point.affine x y).toPoint := by
    rw [Point.toPoint_infinity, Nat.div_eq_of_lt (k.isLt.trans (by decide +kernel)), zero_nsmul]
  obtain ⟨a, rep, onA, image⟩ := run_rep onQ k.val k.isLt 256 _ _ infinity_rep rfl start
  have eq := (Point.toPoint_inj onA (Point.isOnCurve_mul k onQ)).mp
    (image.trans (Point.toPoint_mul k onQ).symm)
  rw [← eq]
  exact rep

end

abbrev basePoint := LiftX.lift

def shared (d : Nat) (q : PointMul.Point) : Vector UInt8 33 :=
  PublicKey.encode (Decompress.coordinates (PointMul.reference d q))

private theorem shared_eq {x y : Fp} (onQ : (Point.affine x y).isOnCurve = true)
    (d : Nat) (h : 0 < d ∧ d < Fn.modulus) :
    encodeResult (Point.mul ⟨d,h.2⟩ (.affine x y)) = .shared (shared d (LiftX.project x y)) := by
  let k : Fn := ⟨d,h.2⟩
  have r := scalar_rep onQ k
  have nz : Point.mul k (.affine x y) ≠ Point.infinity := by
    intro eq
    have group := Point.toPoint_mul k onQ
    rw [eq,Point.toPoint_infinity] at group
    exact valid_scalar_ne_zero _ (finite onQ) d h group.symm
  change encodeResult (Point.mul k _) = _
  cases he : Point.mul k (.affine x y) with
  | infinity => exact (nz he).elim
  | affine u v =>
    rw [he] at r
    have eq : Decompress.coordinates (PointMul.reference d (LiftX.project x y)) = (u.val,v.val) :=
      affine_reference r
    rw [shared,eq]
    rfl

theorem derive_eq (v : Vector UInt8 33) (d : Nat) :
    derive v d = match basePoint v with
    | none => .invalidPeer
    | some q => if PublicKey.valid d then .shared (shared d q) else .invalidScalar := by
  unfold basePoint LiftX.lift derive
  cases h : LiftX.peer v with
  | none => rfl
  | some p =>
    obtain ⟨nz,onQ⟩ := validated h
    cases p with
    | infinity => contradiction
    | affine x y =>
      by_cases good : 0 < d ∧ d < Fn.modulus
      · simp only [dif_pos good, PublicKey.valid, order, good, decide_true, if_true]
        exact shared_eq onQ d good
      · simp only [dif_neg good, dif_neg (show ¬False by simp), PublicKey.valid, order, good, decide_false, Bool.false_eq_true, if_false]

end Crypto.Secp256k1.ECDH
