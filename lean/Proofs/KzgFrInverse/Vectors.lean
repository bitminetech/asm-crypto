import Proofs.KzgFrInverse.PowBits

namespace Crypto.Kzg.FrInverse

open Crypto.Kzg.FrSub (modulus)
open EthLib.Base.ByteOrder (ofLE_toLE toLE)

private theorem check_raw (input : Nat) (valid : input < modulus) :
    referenceBytes (toLE 32 input) =
      toLE 32 (inverseBits.foldl (updatePower input) (radix % modulus)) := by
  have bound : input < 256 ^ 32 := Nat.lt_trans valid (by decide +kernel : modulus < 256 ^ 32)
  have bytes : decode (toLE 32 input) = decodeValue input := by
    rw [decode, ofLE_toLE, Nat.mod_eq_of_lt bound]
  rw [referenceBytes, bytes, encode, ← inverse_value (decodeValue input), encode_decodeValue input valid]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem reference_vectors :
    referenceBytes (toLE 32 0x0) = toLE 32 0x0 ∧
    referenceBytes (toLE 32 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000001fffffffe) = toLE 32 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000001fffffffe ∧
    referenceBytes (toLE 32 0x304962b3598a0adf33189fdfd9789feab1096ff40006900400000003fffffffc) = toLE 32 0xc1258acd66282b7ccc627f7f65e27faac425bfd0001a40100000000ffffffff ∧
    referenceBytes (toLE 32 0x5bc8f5f97cd877d899ad88181ce5880ffb38ec08fffb13fcfffffffd00000003) = toLE 32 0x5bc8f5f97cd877d899ad88181ce5880ffb38ec08fffb13fcfffffffd00000003 ∧
    referenceBytes (toLE 32 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000) = toLE 32 0x6ca4cd798a437e372d66c371974d9e762850b637786bffdb3666166e0c0d6394 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [check_raw _ (by decide +kernel)]
    decide +kernel

end Crypto.Kzg.FrInverse
