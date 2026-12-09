import Proofs.P256PointMul.ShortWeierstrassPort
import Proofs.P256PointMul.InverseOutput
import Proofs.P256PointAdd.EthLibComplete
import Reference.P256PointMul

namespace Crypto.P256.PointMul
open EthLib.Cryptography.Secp256r1 (Fp Montgomery)
open EthLib.Cryptography

abbrev curve := ShortWeierstrass.curve (Fp.toZMod EthLib.Cryptography.Secp256r1.a)
  (Fp.toZMod EthLib.Cryptography.Secp256r1.b)

instance : curve.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by rw [ShortWeierstrass.discriminant_eq]; decide)⟩

private theorem toZMod_two : Fp.toZMod 2 = 2 := by decide
private theorem toZMod_three : Fp.toZMod 3 = 3 := by decide

theorem embedding : ShortWeierstrass.Embedding Fp.toZMod
    (Fp.toZMod EthLib.Cryptography.Secp256r1.a) (Fp.toZMod EthLib.Cryptography.Secp256r1.b) :=
  ⟨Fp.toZMod.injective, map_add _, map_sub _, map_mul _, map_neg _, map_zero _, toZMod_two,
    toZMod_three, Fp.toZMod_inv, rfl, rfl⟩

theorem add_preserves_valid (p q : PointAdd.Point Montgomery)
    (hp : PointAdd.validPoint p) (hq : PointAdd.validPoint q) :
    PointAdd.validPoint (PointAdd.reference p q) := by
  constructor
  · unfold PointDouble.validPoint at *
    change (PointAdd.ethlibPoint (PointAdd.reference p q)).isOnCurve = true
    rw [PointAdd.reference_eq_ethlib_add p q hp hq]
    exact ShortWeierstrass.Point.isOnCurve_add embedding hp.1 hq.1
  · exact add_infinity_coordinates p q hp hq
set_option maxRecDepth 8000
theorem double_eq_self_add (p : Point) (hp : PointAdd.validPoint p) :
    double p = PointAdd.reference p p := by
  have h := PointAdd.reference_self p hp
  have hx := congrArg (fun r : PointDouble.Point Montgomery => r.x) h
  have hy := congrArg (fun r : PointDouble.Point Montgomery => r.y) h
  have hz := congrArg (fun r : PointDouble.Point Montgomery => r.z) h
  change (PointAdd.reference p p).x = (double p).x at hx
  change (PointAdd.reference p p).y = (double p).y at hy
  change (PointAdd.reference p p).z = (double p).z at hz
  generalize he : double p = r
  generalize hf : PointAdd.reference p p = s
  rw [he, hf] at hx hy hz
  cases r; cases s
  simp only [PointAdd.Point.mk.injEq]
  exact ⟨hx.symm, hy.symm, hz.symm⟩

theorem double_preserves_valid (p : Point) (hp : PointAdd.validPoint p) :
    PointAdd.validPoint (double p) := by
  rw [double_eq_self_add p hp]
  exact add_preserves_valid p p hp hp
theorem infinity_valid : PointAdd.validPoint infinity := by
  constructor
  · exact PointDouble.infinity_valid _ (by decide +kernel)
  · intro _
    constructor <;> decide +kernel

theorem round_preserves_valid (scalar bit : Nat) (base p : Point)
    (hb : PointAdd.validPoint base) (hp : PointAdd.validPoint p) :
    PointAdd.validPoint (round scalar base bit p) := by
  unfold round
  split
  · exact add_preserves_valid _ _ (double_preserves_valid p hp) hb
  · exact double_preserves_valid p hp

theorem run_preserves_valid (scalar n : Nat) (base p : Point)
    (hb : PointAdd.validPoint base) (hp : PointAdd.validPoint p) :
    PointAdd.validPoint (run scalar base n p) := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih =>
    exact ih _ (round_preserves_valid scalar n base p hb hp)

theorem reference_preserves_valid (scalar : Nat) (base : Point)
    (hb : PointAdd.validPoint base) : PointAdd.validPoint (reference scalar base) :=
  run_preserves_valid scalar 256 base infinity hb infinity_valid
def toGroup (p : Point) : curve.Point :=
  ShortWeierstrass.Point.toPoint _ _ Fp.toZMod (PointAdd.ethlibPoint p)

theorem toGroup_add (p q : Point) (hp : PointAdd.validPoint p) (hq : PointAdd.validPoint q) :
    toGroup (PointAdd.reference p q) = toGroup p + toGroup q := by
  unfold toGroup
  rw [PointAdd.reference_eq_ethlib_add p q hp hq]
  exact ShortWeierstrass.Point.toPoint_add embedding hp.1 hq.1

theorem toGroup_double (p : Point) (hp : PointAdd.validPoint p) :
    toGroup (double p) = toGroup p + toGroup p := by
  rw [double_eq_self_add p hp]
  exact toGroup_add p p hp hp

theorem toGroup_round (scalar bit : Nat) (base p : Point)
    (hb : PointAdd.validPoint base) (hp : PointAdd.validPoint p) :
    toGroup (round scalar base bit p) =
      if scalar.testBit bit then toGroup p + toGroup p + toGroup base
      else toGroup p + toGroup p := by
  unfold round
  split
  · rw [toGroup_add _ _ (double_preserves_valid p hp) hb, toGroup_double p hp]
  · exact toGroup_double p hp
/-- Numeric value of the same high-bit-first loop, from an accumulator. -/
def accumulate (scalar : Nat) : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => accumulate scalar n (2*a + if scalar.testBit n then 1 else 0)

theorem toGroup_run (scalar n : Nat) (base p : Point) (a : Nat)
    (hb : PointAdd.validPoint base) (hp : PointAdd.validPoint p)
    (ha : toGroup p = a • toGroup base) :
    toGroup (run scalar base n p) = accumulate scalar n a • toGroup base := by
  induction n generalizing p a with
  | zero => exact ha
  | succ n ih =>
    apply ih (round scalar base n p) (2*a + if scalar.testBit n then 1 else 0)
      (round_preserves_valid scalar n base p hb hp)
    rw [toGroup_round scalar n base p hb hp, ha]
    split <;> simp [add_nsmul, mul_nsmul, two_nsmul, nsmul_add]

theorem toGroup_infinity : toGroup infinity = 0 := by
  unfold toGroup PointAdd.ethlibPoint
  rw [PointDouble.ethlibPoint_infinity _ (by decide +kernel)]
  rfl

theorem toGroup_reference (scalar : Nat) (base : Point)
    (hb : PointAdd.validPoint base) :
    toGroup (reference scalar base) = accumulate scalar 256 0 • toGroup base := by
  exact toGroup_run scalar 256 base infinity 0 hb infinity_valid (by simp [toGroup_infinity])
theorem accumulate_eq (scalar n a : Nat) :
    accumulate scalar n a = a * 2^n + scalar % 2^n := by
  induction n generalizing a with
  | zero => simp [accumulate, Nat.mod_one]
  | succ n ih =>
    have hb : (if scalar.testBit n then 1 else 0) = scalar / 2^n % 2 := by
      rcases Nat.mod_two_eq_zero_or_one (scalar / 2^n) with h | h
      · simp [Nat.testBit_eq_decide_div_mod_eq, h]
      · simp [Nat.testBit_eq_decide_div_mod_eq, h]
    rw [accumulate, ih, Nat.pow_succ, Nat.mod_mul, ← hb]
    ring

theorem toGroup_reference_mod (scalar : Nat) (base : Point)
    (hb : PointAdd.validPoint base) :
    toGroup (reference scalar base) = (scalar % 2^256) • toGroup base := by
  rw [toGroup_reference scalar base hb, accumulate_eq]
  simp
end Crypto.P256.PointMul
