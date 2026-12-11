import Reference.BlsFp2Add
import Reference.BlsFpNeg
import EthLib.Cryptography.Bls.Fp2
import EthLib.Cryptography.Proofs.Montgomery.Core

namespace Crypto.BlsFp2NegStandard

open Crypto.BlsFp2Add (Element)

/-- Negate each canonical Montgomery representative independently. -/
def reference (a : Element) : Nat × Nat :=
  (Crypto.BlsFpNeg.reference a.c0, Crypto.BlsFpNeg.reference a.c1)


open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp Fp2)
open EthLib.Cryptography (Montgomery)
open EthLib.Cryptography.Montgomery (Limbs)
open Crypto.BlsFpNeg (modulus)

set_option exponentiation.threshold 384
set_option maxHeartbeats 1500000

def toFp (n : Nat) : Fp :=
  ⟨Limbs.ofNat (n % modulus), by
    have reduced : n % modulus < modulus := Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive
    have fits : n % modulus < 2 ^ (32 * 12) := Nat.lt_trans reduced (by decide +kernel)
    rw [Limbs.val_ofNat, Nat.mod_eq_of_lt fits]
    exact reduced⟩

def fromFp (a : Fp) : Nat := Limbs.val a.limbs

/-- Decode the portable Montgomery representation and evaluate the pinned EthLib operation. -/
def ethlibReference (a : Element) : Nat × Nat :=
  let r : Fp2 := EthLib.Cryptography.Fp2.neg ⟨toFp (ofLE a.c0), toFp (ofLE a.c1)⟩
  (fromFp r.c0, fromFp r.c1)

private theorem representative (n : Nat) (canonical : n < modulus) :
    fromFp (Montgomery.neg (toFp n)) = (modulus - n) % modulus := by
  have fits : n < 2 ^ (32 * 12) := Nat.lt_trans canonical (by decide +kernel)
  have input : Limbs.val (toFp n).limbs = n := by
    change Limbs.val (Limbs.ofNat (n % modulus) : Limbs.T 12) = n
    rw [Nat.mod_eq_of_lt canonical, Limbs.val_ofNat, Nat.mod_eq_of_lt fits]
  have zero : Limbs.val (Montgomery.zero : Fp).limbs = 0 := by decide +kernel
  change Limbs.val (Montgomery.subLimbs Fp.params (Montgomery.zero : Fp).limbs (toFp n).limbs) = _
  rw [Montgomery.subLimbs_spec _ (Montgomery.zero : Fp).lt (toFp n).lt, zero, input]
  rfl

theorem reference_eq_ethlib (a : Element)
    (low : ofLE a.c0 < modulus) (high : ofLE a.c1 < modulus) :
    reference a = ethlibReference a := by
  apply Prod.ext
  · change (modulus - ofLE a.c0) % modulus = fromFp (Montgomery.neg (toFp (ofLE a.c0)))
    exact (representative _ low).symm
  · change (modulus - ofLE a.c1) % modulus = fromFp (Montgomery.neg (toFp (ofLE a.c1)))
    exact (representative _ high).symm

end Crypto.BlsFp2NegStandard
