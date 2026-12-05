import Reference.KzgFrPow
import Proofs.KzgFrPow.Exponent
import Proofs.KzgFrInverse.PowBits

set_option autoImplicit false

namespace Crypto.Kzg.FrPow

open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrInverse (decodeValue encodeValue encode_decodeValue encode_one radix appendBit bitsFromHigh updatePower fold_power)
open EthLib.Base.ByteOrder (ofLE_toLE toLE)
open EthLib.Cryptography.Bls (Fr)

private theorem check_raw (input exponent : Nat) (baseFits : input < modulus) (expFits : exponent < 2 ^ 256) :
    referenceBytes (toLE 32 input) (toLE 32 exponent) =
      toLE 32 ((bitsFromHigh exponent (rounds exponent 256)).foldl (updatePower input) (radix % modulus)) := by
  have bound : input < 256 ^ 32 := Nat.lt_trans baseFits (by decide +kernel : modulus < 256 ^ 32)
  rw [referenceBytes, FrInverse.decode, FrInverse.encode, exponentValue, ofLE_toLE, ofLE_toLE,
    Nat.mod_eq_of_lt bound, Nat.mod_eq_of_lt (show exponent < 256 ^ 32 from expFits)]
  change toLE 32 (encodeValue (Fr.powNat (decodeValue input) exponent)) = _
  have raw := encode_decodeValue input baseFits
  have start : radix % modulus = encodeValue (Fr.powNat (decodeValue input) 0) := by
    rw [Fr.powNat_zero, encode_one]
  have folded := fold_power (decodeValue input) (bitsFromHigh exponent (rounds exponent 256)) 0
  rw [raw, ← start, scanned_bits exponent expFits] at folded
  exact congrArg (toLE 32) folded.symm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem reference_vectors :
    referenceBytes (toLE 32 0) (toLE 32 0) =
      toLE 32 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000001fffffffe ∧
    referenceBytes (toLE 32 0) (toLE 32 5) = toLE 32 0 ∧
    referenceBytes (toLE 32 0x304962b3598a0adf33189fdfd9789feab1096ff40006900400000003fffffffc) (toLE 32 1) =
      toLE 32 0x304962b3598a0adf33189fdfd9789feab1096ff40006900400000003fffffffc ∧
    referenceBytes (toLE 32 0x486e140d064f104ecca4efcfc634efe0098e27ee0009d80600000005fffffffa) (toLE 32 29) =
      toLE 32 0x528eca3e99b0daab5ab30ed46f2c90e6497416fe364fe83d5cddd890a3219d99 ∧
    referenceBytes (toLE 32 0x304962b3598a0adf33189fdfd9789feab1096ff40006900400000003fffffffc) (toLE 32 (2 ^ 255)) =
      toLE 32 0x362797df45da90f9ce8b0d5d7bb74fcabaa21be5b511033c323a11b6b311a2c ∧
    referenceBytes (toLE 32 0x4c9cf6d363b9de5cc83b7a7960bb7c566d9f3df00120c0b0000000afffffff5) (toLE 32 (2 ^ 256 - 1)) =
      toLE 32 0x296519030ad7497eacf1b788d188d2fa100d8e334505eae8fecbc716ad010284 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals rw [check_raw _ _ (by decide +kernel) (by decide +kernel)] <;> decide +kernel

end Crypto.Kzg.FrPow
