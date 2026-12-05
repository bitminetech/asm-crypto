import Proofs.KzgRootsOfUnity.Shift

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity

open Crypto.Kzg.FrInverse (radix encode encodeValue encode_one appendBit updatePower bitsFromHigh fold_power)
open Crypto.Kzg.FrPow (rounds scanned_bits)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Base.ByteOrder (toLE)

private theorem exponent_product_fits (order : Nat) (i : Fin order) : exponent order * i.val < 2 ^ 256 := by
  have within := Nat.mul_le_mul_left (exponent order) i.isLt.le
  have divide : exponent order * order ≤ Fr.modulus - 1 := Nat.div_mul_le_self _ _
  exact (within.trans divide).trans_lt (by decide +kernel)

private theorem raw_vector (order : Nat) (i : Fin order) :
    (reference order)[i.val]'(by rw [size_reference]; exact i.isLt) =
      toLE 32 ((bitsFromHigh (exponent order * i.val) (rounds (exponent order * i.val) 256)).foldl
        (updatePower (7 * radix % Crypto.Kzg.FrSub.modulus)) (radix % Crypto.Kzg.FrSub.modulus)) := by
  rw [reference_at, root, ← Fr.powNat_mul]
  change toLE 32 (encodeValue (Fr.powNat generator (exponent order * i.val))) = _
  have start : radix % Crypto.Kzg.FrSub.modulus = encodeValue (Fr.powNat generator 0) := by
    rw [Fr.powNat_zero, encode_one]
  have seven : encodeValue generator = 7 * radix % Crypto.Kzg.FrSub.modulus := by
    rw [encodeValue]
    congr 2
    decide +kernel
  have folded := fold_power generator (bitsFromHigh (exponent order * i.val) (rounds (exponent order * i.val) 256)) 0
  rw [seven, ← start, scanned_bits _ (exponent_product_fits order i)] at folded
  exact congrArg (toLE 32) folded.symm

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem reference_vectors :
    (reference 2)[0]'(by rw [size_reference]; decide) = toLE 32 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000001fffffffe ∧
    (reference 2)[1]'(by rw [size_reference]; decide) = toLE 32 0x5bc8f5f97cd877d899ad88181ce5880ffb38ec08fffb13fcfffffffd00000003 ∧
    (reference 4)[1]'(by rw [size_reference]; decide) = toLE 32 0x4d2ce4052d598374ce9a0dbf25667a26072f01406006b9fef3b05674aa89cfb1 ∧
    (reference 4)[3]'(by rw [size_reference]; decide) = toLE 32 0x26c0c34dfc43f9d3649fca48e43b5ddf4c8ea2c29ff7a2000c4fa98a55763050 ∧
    (reference 8)[5]'(by rw [size_reference]; decide) = toLE 32 0x1f35a4ec06ff7a2cf34408cfb34b26a8e4fba97fb2a061a79130b669d3bd1009 ∧
    (reference 4096)[1]'(by rw [size_reference]; decide) = toLE 32 0x43b3dbca4a915ae16857bc5c7cce57b048cdf5b99dff177f2df262c09458a39 ∧
    (reference 8192)[8191]'(by rw [size_reference]; decide) = toLE 32 0x2415d7709dbce1626042c8dbee0557f8eb71fd259b69cc1a507dbef9a1355e75 ∧
    (reference 4294967296)[1]'(by rw [size_reference]; decide) = toLE 32 0x5bf3adda19e9b27b0af53ae352a31e645b1b4c801819d7ecb9b58d8c5f0e466a ∧
    (reference 4294967296)[4294967295]'(by rw [size_reference]; decide) = toLE 32 0x2d2fc049658afd43f9c3f1d75f7a3b2745f37b7f96b6cad34256481adcf3219a := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [raw_vector 2 ⟨0, by decide⟩]; decide +kernel
  · rw [raw_vector 2 ⟨1, by decide⟩]; decide +kernel
  · rw [raw_vector 4 ⟨1, by decide⟩]; decide +kernel
  · rw [raw_vector 4 ⟨3, by decide⟩]; decide +kernel
  · rw [raw_vector 8 ⟨5, by decide⟩]; decide +kernel
  · rw [raw_vector 4096 ⟨1, by decide⟩]; decide +kernel
  · rw [raw_vector 8192 ⟨8191, by decide⟩]; decide +kernel
  · rw [raw_vector 4294967296 ⟨1, by decide⟩]; decide +kernel
  · rw [raw_vector 4294967296 ⟨4294967295, by decide⟩]; decide +kernel

end Crypto.Kzg.RootsOfUnity
