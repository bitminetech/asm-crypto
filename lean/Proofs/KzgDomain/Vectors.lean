import Proofs.KzgRootsOfUnity.Shift
import Proofs.KzgDomain.Reference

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

end Crypto.Kzg.RootsOfUnity

namespace Crypto.Kzg.Domain

open EthLib.Base.ByteOrder (toLE)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem reference_vectors :
    reference[0]'(by rw [reference_size]; decide) = toLE 32 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000001fffffffe ∧
    reference[1]'(by rw [reference_size]; decide) = toLE 32 0x5bc8f5f97cd877d899ad88181ce5880ffb38ec08fffb13fcfffffffd00000003 ∧
    reference[2]'(by rw [reference_size]; decide) = toLE 32 0x4d2ce4052d598374ce9a0dbf25667a26072f01406006b9fef3b05674aa89cfb1 ∧
    reference[13]'(by rw [reference_size]; decide) = toLE 32 0x25d5b0e3b2a99c1830fe317c9e22eabd53c8088a747340e3a04bf387ba3f636b ∧
    reference[1024]'(by rw [reference_size]; decide) = toLE 32 0x00edba7d83a038faaf909c5bf198f01882fa97dcb8e77487f4a46fbb8dc619e5 ∧
    reference[2047]'(by rw [reference_size]; decide) = toLE 32 0x02fb078f4f460a37c41f72805d4930905af8909b4bdf67d7c22aee4c9ac9ca75 ∧
    reference[2048]'(by rw [reference_size]; decide) = toLE 32 0x043b3dbca4a915ae16857bc5c7cce57b048cdf5b99dff177f2df262c09458a39 ∧
    reference[4095]'(by rw [reference_size]; decide) = toLE 32 0x19d942664e21e4197c49eacd4ce1d4cfb8f1f8b31fe9c19f5e13f9137e7e766d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [reference_at ⟨0, by decide⟩, Crypto.Kzg.RootsOfUnity.raw_vector]
    decide +kernel
  · rw [reference_at ⟨1, by decide⟩, Crypto.Kzg.RootsOfUnity.raw_vector]
    decide +kernel
  · rw [reference_at ⟨2, by decide⟩, Crypto.Kzg.RootsOfUnity.raw_vector]
    decide +kernel
  · rw [reference_at ⟨13, by decide⟩, Crypto.Kzg.RootsOfUnity.raw_vector]
    decide +kernel
  · rw [reference_at ⟨1024, by decide⟩, Crypto.Kzg.RootsOfUnity.raw_vector]
    decide +kernel
  · rw [reference_at ⟨2047, by decide⟩, Crypto.Kzg.RootsOfUnity.raw_vector]
    decide +kernel
  · rw [reference_at ⟨2048, by decide⟩, Crypto.Kzg.RootsOfUnity.raw_vector]
    decide +kernel
  · rw [reference_at ⟨4095, by decide⟩, Crypto.Kzg.RootsOfUnity.raw_vector]
    decide +kernel

end Crypto.Kzg.Domain
