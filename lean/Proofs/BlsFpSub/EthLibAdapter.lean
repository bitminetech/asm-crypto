import Proofs.BlsFpSub.Limbs
import Proofs.BlsFp6Mul.EthLibAdapter

namespace Crypto.BlsFpSub

open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFp6Mul (toFp fromFp fromFp_toFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp)
open EthLib.Cryptography.Montgomery (Limbs subLimbs_spec)

/-- EthLib operates on canonical Montgomery representatives, not decoded integers. -/
def ethlibReference (a b : FieldElement) : Nat :=
  fromFp (toFp (ofLE a) - toFp (ofLE b))

set_option maxHeartbeats 2000000 in
theorem ethlib_agreement (a b : FieldElement)
    (ha : ofLE a < modulus) (hb : ofLE b < modulus) :
    ethlibReference a b = reference a b := by
  have sub (x y : Fp) : fromFp (x - y) = (fromFp x + modulus - fromFp y) % modulus := by
    change Limbs.val (EthLib.Cryptography.Montgomery.subLimbs Fp.params x.limbs y.limbs) = _
    exact subLimbs_spec Fp.params x.lt y.lt
  rw [ethlibReference, sub, fromFp_toFp, fromFp_toFp,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, reference]

theorem residues_ethlib (a b : Crypto.BlsFpNeg.Words)
    (ha : a.value < modulus) (hb : b.value < modulus) :
    (subtractResidues a b).value = ethlibReference a.bytes b.bytes := by
  rw [ethlib_agreement a.bytes b.bytes
    (by simpa [Crypto.BlsFpNeg.ofLE_words] using ha)
    (by simpa [Crypto.BlsFpNeg.ofLE_words] using hb)]
  exact residues_reference a b ha hb

#print axioms ethlib_agreement
#print axioms residues_ethlib
end Crypto.BlsFpSub
