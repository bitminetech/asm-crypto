import Proofs.KzgFft.Half

namespace Crypto.Kzg.Fft
open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (decodeValue inverse_power inverseExponent modulus_agrees)

private theorem ofNat_mul (a b : Nat) : Fr.ofNat (a*b) = Fr.ofNat a * Fr.ofNat b := by
  apply Fr.val_injective
  rw [Fr.val_ofNat,Fr.val_mul,Fr.val_ofNat,Fr.val_ofNat]
  exact Nat.mul_mod _ _ _

private theorem pow_two (k : Nat) : Fr.ofNat (2^k) = Fr.powNat (Fr.ofNat 2) k := by
  induction k with
  | zero => rw [Fr.powNat_zero];decide +kernel
  | succ k ih => rw [Nat.pow_succ,ofNat_mul,ih,Fr.powNat_succ,Fr.mul_comm]

theorem scale_pow (k : Nat) : scale k = Fr.powNat (Fr.ofNat 2).inverse k := by
  rw [scale,pow_two,inverse_power,inverse_power,← Fr.powNat_mul,← Fr.powNat_mul,Nat.mul_comm]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem two_inv : Fr.ofNat 2 * (Fr.ofNat 2).inverse = Fr.one := by decide +kernel

theorem scale_cancel (k : Nat) : Fr.ofNat (2^k) * scale k = Fr.one := by
  induction k with
  | zero => rw [pow_two,scale_pow,Fr.powNat_zero,Fr.powNat_zero,Fr.mul_one]
  | succ k ih =>
    rw [scale_pow,pow_two,Fr.powNat_succ,Fr.powNat_succ,← scale_pow,← pow_two,
      ← Fr.mul_assoc,Fr.mul_comm (Fr.ofNat 2),Fr.mul_assoc _ (Fr.ofNat 2),two_inv,Fr.mul_one,ih]

private theorem decode_mul (a b : Nat) : decodeValue a * Fr.ofNat b = decodeValue (a*b) := by
  rw [decodeValue,decodeValue,← ofNat_mul]
  apply Fr.val_injective
  rw [Fr.val_ofNat,Fr.val_ofNat,modulus_agrees,Nat.mod_mod,Nat.mod_mul_mod,Nat.mul_right_comm]

private theorem twice (a : Fr) : a + a = a * Fr.ofNat 2 := by
  rw [show Fr.ofNat 2 = Fr.one + Fr.one by decide +kernel,Fr.mul_comm,Fr.add_mul,
    Fr.one_mul]

theorem scale_eq {k : Nat} (valid : k < 59) : half k + half k = scale k := by
  have product : (half k + half k) * Fr.ofNat (2^k) = Fr.one := by
    rw [twice,half,decode_mul,decode_mul,← Nat.pow_succ,← Nat.pow_add,
      show 255-k+1+k = 256 by omega]
    decide +kernel
  calc
    _ = (half k + half k) * (Fr.ofNat (2^k) * scale k) := by rw [scale_cancel,Fr.mul_one]
    _ = _ := by rw [← Fr.mul_assoc,product,Fr.one_mul]

#print axioms scale_eq
end Crypto.Kzg.Fft
