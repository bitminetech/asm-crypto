import Proofs.Secp256k1LiftX.Sqrt
import Reference.P256ModPow

namespace Crypto.Secp256k1.LiftX

open EthLib.Cryptography.Secp256k1 (Fp)
open Crypto.Secp256k1.PointAdd (prime)
open Crypto.Secp256k1.PublicKey (scaled)
set_option maxRecDepth 20000

open Crypto.P256.ModMul (radix referenceValue)

def montgomery (x : Nat) : Nat := (x * radix) % prime

theorem primePositive : 0 < prime := by decide +kernel

theorem montgomery_range (x : Nat) : montgomery x < prime :=
  Nat.mod_lt _ primePositive

theorem product_range (x y : Nat) : referenceValue prime x y < prime := by
  unfold referenceValue
  apply Int.ofNat_lt.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt primePositive))]
  exact Int.emod_lt_of_pos _ (by exact_mod_cast primePositive)

private theorem castMod (x : Nat) : ((x % prime : Nat) : ZMod prime) = x :=
  (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod _ _)

private theorem castMontgomery (x : Nat) : (montgomery x : ZMod prime) = (x : ZMod prime) * (radix : ZMod prime) := by
  rw [montgomery, castMod, Nat.cast_mul]

private theorem product_cast (x y : Nat) :
    (referenceValue prime x y : ZMod prime) = (x : ZMod prime) * (y : ZMod prime) * (radix.gcdA prime : ZMod prime) := by
  let product : Int := (x : Int) * (y : Int) * radix.gcdA prime
  have pos : 0 ≤ product % (prime : Int) := Int.emod_nonneg _ (by exact_mod_cast Nat.ne_of_gt primePositive)
  change (((product % (prime : Int)).toNat : Nat) : ZMod prime) = _
  rw [← Int.cast_natCast, Int.toNat_of_nonneg pos]
  have modEq : ((product % (prime : Int) : Int) : ZMod prime) = (product : ZMod prime) :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).2 (Int.emod_emod _ _)
  rw [modEq]
  simp [product]

private theorem radix_unit : (radix : ZMod prime) * (radix.gcdA prime : ZMod prime) = 1 := by
  rw [← Int.cast_natCast, ← Int.cast_mul, ← Int.cast_one]
  exact (ZMod.intCast_eq_intCast_iff' _ _ _).2 (by decide +kernel)

private theorem bounded_congruent {a b : Nat} (aBound : a < prime) (bBound : b < prime)
    (congruence : (a : ZMod prime) = b) : a = b := by
  have eq := (ZMod.natCast_eq_natCast_iff' _ _ _).1 congruence
  simpa only [Nat.mod_eq_of_lt aBound, Nat.mod_eq_of_lt bBound] using eq

theorem montgomery_encode (x : Nat) :
    referenceValue prime x (radix ^ 2 % prime) = montgomery x := by
  apply bounded_congruent (product_range _ _) (montgomery_range _)
  simp only [product_cast, castMontgomery, castMod, Nat.cast_pow]
  calc
    _ = (x : ZMod prime) * (radix : ZMod prime) * ((radix : ZMod prime) * (radix.gcdA prime : ZMod prime)) := by ring
    _ = _ := by rw [radix_unit, mul_one]; simp only [radix, Crypto.P256.ModMul.wordRadix, Nat.cast_pow]


def enc (x : Fp) : Nat := montgomery x.val
theorem enc_range (x : Fp) : enc x < prime := montgomery_range _

theorem scaled_eq (x : Nat) :
    (scaled x).raw.val = montgomery x :=
  EthLib.Cryptography.Word64.rawOfNat_val _ ((montgomery_range x).trans Fp.modulus_lt_two_pow)

private theorem cast_val (x : Fp) : (x.val : ZMod prime) = Fp.toZMod x := by
  exact ZMod.natCast_zmod_val (Fp.toZMod x)

private theorem cast_enc (x : Fp) : (enc x : ZMod prime) = Fp.toZMod x * (radix : ZMod prime) := by
  rw [enc, castMontgomery, cast_val]

theorem enc_mul (x y : Fp) :
    referenceValue prime (enc x) (enc y) = enc (x * y) := by
  apply bounded_congruent (product_range _ _) (enc_range _)
  simp only [product_cast, cast_enc, map_mul]
  calc
    _ = Fp.toZMod x * Fp.toZMod y * (radix : ZMod prime) *
        ((radix : ZMod prime) * (radix.gcdA prime : ZMod prime)) := by ring
    _ = _ := by rw [radix_unit, mul_one]

theorem enc_decode (x : Fp) :
    referenceValue prime (enc x) 1 = x.val := by
  apply bounded_congruent (product_range _ _) x.isLt
  rw [product_cast, cast_enc, Nat.cast_one, mul_one, mul_assoc, radix_unit, mul_one, cast_val]

theorem enc_add (x y : Fp) : (enc x + enc y) % prime = enc (x + y) := by
  apply bounded_congruent (Nat.mod_lt _ primePositive) (enc_range _)
  rw [castMod, Nat.cast_add, cast_enc, cast_enc, cast_enc, map_add, add_mul]

theorem enc_neg (x : Fp) : (0 + prime - enc x) % prime = enc (-x) := by
  apply bounded_congruent (Nat.mod_lt _ primePositive) (enc_range _)
  rw [castMod, zero_add, Nat.cast_sub (enc_range x).le,
    ZMod.natCast_self, zero_sub, cast_enc, cast_enc, Fp.toZMod_neg, neg_mul]

theorem enc_pow (x : Fp) :
    Crypto.P256.ModPow.referenceValue prime (enc x) exponent = enc (x.pow exponent) := by
  unfold Crypto.P256.ModPow.referenceValue Crypto.P256.ModPow.decodeMont
  rw [enc_decode]
  change montgomery _ = _
  apply bounded_congruent (montgomery_range _) (enc_range _)
  rw [castMontgomery, Nat.cast_pow, cast_val, cast_enc, Fp.toZMod_pow _ _ (by decide +kernel)]

theorem enc_injective (x y : Fp) : enc x = enc y ↔ x = y := by
  refine ⟨fun h => Fp.toZMod.injective ?_, congrArg enc⟩
  have eq := congrArg (fun z : Nat => (z : ZMod prime)) h
  change (enc x : ZMod prime) = (enc y : ZMod prime) at eq
  rw [cast_enc,cast_enc] at eq
  exact mul_right_cancel₀ (left_ne_zero_of_mul_eq_one radix_unit) eq

end Crypto.Secp256k1.LiftX
