import Reference.BlsFpMul
import EthLib.Cryptography.Bls.HashToCurve
import EthLib.Cryptography.Proofs.Montgomery.Core
import Mathlib.Data.ZMod.Basic

namespace Crypto.BlsFpFromBytes64

open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpMul (radixInverse)
open EthLib.Base.ByteOrder (ofBE ofBE_eq_foldl foldl_ofBE ofBE_lt)
open EthLib.Cryptography.Bls (Fp)
open EthLib.Cryptography.Montgomery (Limbs mulLimbs_spec)

def radix : Nat := 2 ^ 384

def radixSquared : Nat := radix ^ 2 % modulus

def radixCubed : Nat := radix ^ 3 % modulus

theorem radix_squared_canonical : radixSquared < modulus := by decide +kernel

theorem radix_cubed_canonical : radixCubed < modulus := by decide +kernel

def reference (bytes : ByteArray) : Fp :=
  EthLib.Cryptography.Bls.HashToCurve.fpFromBytesL bytes

def representative (a : Fp) : Nat := Limbs.val a.limbs

def combine (low high : Nat) : Nat :=
  (Crypto.BlsFpMul.referenceValue low radixSquared +
    Crypto.BlsFpMul.referenceValue high radixCubed) % modulus

private theorem montgomery_factor (n k factor : Nat)
    (h : k * radixInverse % modulus = factor % modulus) :
    Crypto.BlsFpMul.referenceValue n k = n * factor % modulus := by
  unfold Crypto.BlsFpMul.referenceValue
  rw [Nat.mul_assoc, Nat.mul_mod n (k * radixInverse), h, ← Nat.mul_mod]

theorem combine_correct (low high : Nat) :
    combine low high = (radix * high + low) * radix % modulus := by
  unfold combine
  rw [montgomery_factor low radixSquared radix (by decide +kernel),
    montgomery_factor high radixCubed (radix * radix) (by decide +kernel),
    ← Nat.add_mod]
  rw [Nat.add_mul, Nat.add_comm (low * radix), ← Nat.mul_assoc high, Nat.mul_comm high radix, Nat.mul_assoc]

private theorem ofBE_append (head tail : List UInt8) :
    ofBE (head ++ tail) = 256 ^ tail.length * ofBE head + ofBE tail := by
  rw [ofBE_eq_foldl (head ++ tail), List.foldl_append, ← ofBE_eq_foldl head, foldl_ofBE]

private theorem radix_cancel :
    ((radix : Nat) : ZMod modulus) * (radixInverse : ZMod modulus) = 1 := by
  rw [← Nat.cast_mul, ← ZMod.natCast_mod]
  decide +kernel

private theorem raw_of_nat {words : Nat} [EthLib.Cryptography.Montgomery.Words words]
    [Limbs words] (m : EthLib.Cryptography.Montgomery.Modulus words) (n : Nat)
    (fits : n % m.p < 2 ^ (32 * words)) :
    2 ^ (32 * words) * Limbs.val (EthLib.Cryptography.Montgomery.ofNat (M := m) n).limbs % m.p =
      Limbs.val m.r2 * (n % m.p) % m.p := by
  change 2 ^ (32 * words) * Limbs.val (m.mul m.r2 (Limbs.ofNat (n % m.p))) % m.p =
    Limbs.val m.r2 * (n % m.p) % m.p
  rw [m.mul_spec m.r2 (Limbs.ofNat (n % m.p)) m.r2_lt,
    (mulLimbs_spec m m.r2 m.r2_lt (Limbs.ofNat (n % m.p))).2,
    Limbs.val_ofNat, Nat.mod_eq_of_lt fits]

set_option exponentiation.threshold 384 in
set_option maxHeartbeats 1800000 in
theorem reference_representative (bytes : ByteArray) :
    representative (reference bytes) = ofBE bytes.data.toList * radix % modulus := by
  let n := ofBE bytes.data.toList
  have reduced : n % Fp.params.p < 2 ^ (32 * 12) :=
    Nat.lt_trans (Nat.mod_lt _ Fp.params.pos) (by decide)
  have fixed : Limbs.val Fp.params.r2 = radixSquared := by decide +kernel
  have formula := raw_of_nat Fp.params n reduced
  rw [fixed] at formula
  have encoded :
      radix * representative (reference bytes) % modulus = radixSquared * (n % modulus) % modulus := formula
  have cast_eq := congrArg (Nat.cast : Nat → ZMod modulus) encoded
  simp only [ZMod.natCast_mod, Nat.cast_mul] at cast_eq
  have rsq : (radixSquared : ZMod modulus) = (radix : ZMod modulus) * (radix : ZMod modulus) := by
    rw [radixSquared, ZMod.natCast_mod, Nat.cast_pow, pow_two]
  rw [rsq] at cast_eq
  have cancel (x : ZMod modulus) :
      (radixInverse : ZMod modulus) * ((radix : ZMod modulus) * x) = x := by
    rw [← mul_assoc, mul_comm (radixInverse : ZMod modulus), radix_cancel, one_mul]
  have enc : (representative (reference bytes) : ZMod modulus) =
      (n : ZMod modulus) * (radix : ZMod modulus) := by
    rw [mul_assoc] at cast_eq
    have eq := congrArg (fun x : ZMod modulus => (radixInverse : ZMod modulus) * x) cast_eq
    change (radixInverse : ZMod modulus) * ((radix : ZMod modulus) *
        (representative (reference bytes) : ZMod modulus)) =
      (radixInverse : ZMod modulus) * ((radix : ZMod modulus) *
        ((radix : ZMod modulus) * (n : ZMod modulus))) at eq
    rw [cancel, cancel, mul_comm] at eq
    exact eq
  have vals := congrArg ZMod.val enc
  have canonical : representative (reference bytes) < modulus := (reference bytes).lt
  rw [ZMod.val_natCast_of_lt canonical, ← Nat.cast_mul, ZMod.val_natCast] at vals
  exact vals

set_option exponentiation.threshold 384 in
theorem equal_of_split (bytes : ByteArray) (high low : List UInt8)
    (split : bytes.data.toList = high ++ low) (size : low.length = 48) :
    combine (ofBE low) (ofBE high) = representative (reference bytes) := by
  rw [combine_correct, reference_representative, split, ofBE_append, size]
  rfl

end Crypto.BlsFpFromBytes64
