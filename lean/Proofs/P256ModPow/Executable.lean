import Proofs.P256ModPow.Exponent

namespace Crypto.P256.ModPow

open Crypto.P256.ModMul (NumberBytes radix)
open EthLib.Base.ByteOrder (ofLE toLE)

private def powerResidue (m base : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | n + 1, exponent =>
    let half := powerResidue m base n (exponent / 2)
    (half * half * base ^ (exponent % 2)) % m

private theorem product_residue (m a b c : Nat) :
    ((a % m) * (b % m) * c) % m = (a * b * c) % m := by
  rw [Nat.mul_mod ((a % m) * (b % m)) c m, Nat.mul_mod (a * b) c m,
    ← Nat.mul_mod a b m]

private theorem powerResidue_eq (m base bits exponent : Nat) (bounded : exponent < 2 ^ bits) :
    powerResidue m base bits exponent = base ^ exponent % m := by
  induction bits generalizing exponent with
  | zero =>
    have zero : exponent = 0 := by simpa using bounded
    simp [powerResidue, zero]
  | succ bits ih =>
    have half : exponent / 2 < 2 ^ bits := by rw [Nat.pow_succ] at bounded; omega
    have split : base ^ exponent = base ^ (exponent / 2) * base ^ (exponent / 2) * base ^ (exponent % 2) := by
      conv_lhs => rw [show exponent = exponent / 2 + exponent / 2 + exponent % 2 by omega, pow_add, pow_add]
    rw [powerResidue, ih _ half, product_residue, split]

private theorem ofLE_bound (bytes : NumberBytes) : ofLE bytes < 2 ^ 256 := by
  have bound := EthLib.Base.ByteOrder.ofLE_lt bytes
  simpa using bound

def executableBytes (m base exponent : NumberBytes) : NumberBytes :=
  let modulus := ofLE m
  toLE 32 (encodeMont modulus (powerResidue modulus (decodeMont modulus (ofLE base)) 256 (ofLE exponent)))

theorem executableBytes_eq (m base exponent : NumberBytes) : executableBytes m base exponent = referenceBytes m base exponent := by
  simp only [executableBytes, referenceBytes, referenceValue]
  rw [powerResidue_eq _ _ _ _ (ofLE_bound exponent)]
  simp only [encodeMont, radix]
  rw [Nat.mul_mod (_ % _) _ _, Nat.mod_mod, ← Nat.mul_mod]

end Crypto.P256.ModPow
