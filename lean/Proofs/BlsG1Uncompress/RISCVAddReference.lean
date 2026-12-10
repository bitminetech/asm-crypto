import Proofs.BlsG1Uncompress.RISCVAddStandardResult
import Proofs.BlsG1Uncompress.Arithmetic

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.BlsFpNeg (Words FieldElement modulus)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)

private theorem positive_modulus : 0 < modulus := by decide +kernel
private theorem fits_modulus : modulus < 256 ^ 48 := by decide +kernel

theorem add_ethlib_canonical (a b : FieldElement)
    (ha : ofLE a < modulus) (hb : ofLE b < modulus) :
    Crypto.BlsFpAdd.ethlibReference a b < modulus := by
  rw [Crypto.BlsFpAdd.ethlib_agreement a b ha hb, Crypto.BlsFpAdd.reference]
  exact Nat.mod_lt _ positive_modulus

theorem standard_cube_canonical (x : FieldElement) :
    ofLE (Crypto.BlsFpMul.referenceBytes (Crypto.BlsFpMul.referenceBytes x x) x) < modulus := by
  unfold Crypto.BlsFpMul.referenceBytes
  rw [ofLE_toLE]
  unfold Crypto.BlsFpMul.referenceValue
  rw [Nat.mod_eq_of_lt ((Nat.mod_lt _ positive_modulus).trans fits_modulus)]
  exact Nat.mod_lt _ positive_modulus

theorem standard_rhs_formula (x : FieldElement) :
    ofLE (Crypto.BlsG1Uncompress.rhs x) =
      (ofLE (Crypto.BlsFpMul.referenceBytes (Crypto.BlsFpMul.referenceBytes x x) x) + 4 * 2 ^ 384 % modulus) % modulus := by
  unfold Crypto.BlsG1Uncompress.rhs Crypto.BlsFpAdd.reference
  rw [ofLE_toLE, Nat.mod_eq_of_lt ((Nat.mod_lt _ positive_modulus).trans fits_modulus)]
  change (_ + ofLE (toLE 48 (4 * 2 ^ 384 % modulus))) % modulus = _
  rw [ofLE_toLE, Nat.mod_eq_of_lt ((Nat.mod_lt _ positive_modulus).trans fits_modulus)]

theorem add_reference_rhs (x : FieldElement) (four : Words)
    (fourValue : four.value = 4 * 2 ^ 384 % modulus) :
    Crypto.BlsFpAdd.ethlibReference (Crypto.BlsFpMul.referenceBytes (Crypto.BlsFpMul.referenceBytes x x) x) four.bytes =
      ofLE (Crypto.BlsG1Uncompress.rhs x) := by
  have bound : ofLE four.bytes < modulus := by
    rw [Crypto.BlsFpNeg.ofLE_words, fourValue]
    exact Nat.mod_lt _ positive_modulus
  rw [Crypto.BlsFpAdd.ethlib_agreement _ _ (standard_cube_canonical x) bound,
    Crypto.BlsFpAdd.reference, Crypto.BlsFpNeg.ofLE_words, fourValue, standard_rhs_formula]

end Crypto.BlsG1Uncompress.RISCV64
