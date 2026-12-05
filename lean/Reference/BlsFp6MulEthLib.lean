import Reference.BlsFp6Mul
import EthLib.Cryptography.Bls.Fp6
import EthLib.Cryptography.Proofs.Montgomery.Core

namespace Crypto.BlsFp6Mul

open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp6Neg (Element Value)
open EthLib.Cryptography (Montgomery)
open EthLib.Cryptography.Bls (Fp Fp2 Fp6)
open EthLib.Cryptography.Montgomery (Limbs)

set_option exponentiation.threshold 384 in
private theorem reduced_fits (n : Nat) : n % modulus < 2 ^ (32 * 12) :=
  Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)

def toFp (n : Nat) : Fp :=
  ⟨Limbs.ofNat (n % modulus), by
    rw [Limbs.val_ofNat, Nat.mod_eq_of_lt (reduced_fits n)]
    exact Nat.mod_lt _ (by decide)⟩

def fromFp (a : Fp) : Nat := Limbs.val a.limbs

def toFp2 (a : Nat × Nat) : Fp2 := ⟨toFp a.1, toFp a.2⟩

def fromFp2 (a : Fp2) : Nat × Nat := (fromFp a.c0, fromFp a.c1)

def toFp6 (a : Element) : Fp6 :=
  ⟨toFp2 (Crypto.BlsFp6MulV.representative a.c0),
   toFp2 (Crypto.BlsFp6MulV.representative a.c1),
   toFp2 (Crypto.BlsFp6MulV.representative a.c2)⟩

def fromFp6 (a : Fp6) : Value := (fromFp2 a.c0, fromFp2 a.c1, fromFp2 a.c2)

/-- Decode native little-endian Montgomery limbs, multiply using the pinned EthLib Fp6
    reference, and return the canonical Montgomery representatives. -/
def ethlibReference (a b : Element) : Value := fromFp6 (Fp6.mul (toFp6 a) (toFp6 b))

end Crypto.BlsFp6Mul
