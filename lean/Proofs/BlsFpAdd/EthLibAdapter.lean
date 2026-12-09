import Proofs.BlsFpAdd.Limbs
import Proofs.BlsFp6Mul.EthLibAdapter

namespace Crypto.BlsFpAdd

open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFp6Mul (toFp fromFp fromFp_toFp)
open EthLib.Base.ByteOrder (ofLE)
open EthLib.Cryptography.Bls (Fp)
open EthLib.Cryptography.Montgomery (Limbs addLimbs_spec)

/-- EthLib operates on canonical Montgomery representatives, not decoded integers. -/
def ethlibReference (a b : FieldElement) : Nat :=
  fromFp (toFp (ofLE a) + toFp (ofLE b))

theorem ethlib_agreement (a b : FieldElement)
    (ha : ofLE a < modulus) (hb : ofLE b < modulus) :
    ethlibReference a b = reference a b := by
  have add (x y : Fp) : fromFp (x + y) = (fromFp x + fromFp y) % modulus := by
    change Limbs.val (EthLib.Cryptography.Montgomery.addCore x.limbs y.limbs Fp.params.pLimbs) = _
    rw [EthLib.Cryptography.Montgomery.addCore]
    exact addLimbs_spec Fp.params x.limbs y.limbs x.lt y.lt
  rw [ethlibReference, add, fromFp_toFp, fromFp_toFp,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, reference]

theorem residues_ethlib (a b : Crypto.BlsFpNeg.Words)
    (ha : a.value < modulus) (hb : b.value < modulus) :
    (addResidues a b).value = ethlibReference a.bytes b.bytes := by
  rw [ethlib_agreement a.bytes b.bytes
    (by simpa [Crypto.BlsFpNeg.ofLE_words] using ha)
    (by simpa [Crypto.BlsFpNeg.ofLE_words] using hb)]
  exact residues_reference a b ha hb

#print axioms ethlib_agreement
#print axioms residues_ethlib
end Crypto.BlsFpAdd
