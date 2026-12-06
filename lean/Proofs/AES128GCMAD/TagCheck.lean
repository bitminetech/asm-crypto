import Reference.AES128GCMAD
import EthLib.Base.Proofs.ByteOrder
import Arm64.Trusted.ISA.Semantics
import Proofs.ChaCha20.KernelBV

namespace Crypto.AES128GCMAD

open Crypto.Reference
open EthLib.Base.ByteOrder (ofBE ofBE_lt toBE toBE_ofBE)
open EthLib.Cryptography.Aes (Block)

def suppliedTag (sealed : ByteArray) (h : 16 ≤ sealed.size) : Block :=
  ⟨(gcmSuppliedTag sealed).data, gcmSuppliedTag_size sealed h⟩

theorem tagMatches_iff_block (schedule : AES128Schedule) (iv : GcmIv) (sealed associated : ByteArray)
    (h : 16 ≤ sealed.size) :
    gcmTagMatches schedule iv sealed associated ↔
      suppliedTag sealed h = gcmTag schedule iv associated (gcmEncryptedPayload sealed) := by
  change (suppliedTag sealed h).toArray = (gcmTag schedule iv associated (gcmEncryptedPayload sealed)).toArray ↔ _
  exact Vector.toArray_inj

theorem tagBlock_injective : Function.Injective gcmBlockValue := by
  have roundtrip (block : Block) : toBE 16 (gcmBlockValue block).toNat = block := by
    have fits : ofBE block.toList < 2 ^ 128 := by
      simpa only [Vector.length_toList] using ofBE_lt block.toList
    rw [gcmBlockValue, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, toBE_ofBE]
  intro a b h
  rw [← roundtrip a, ← roundtrip b, h]

private theorem append_words_eq (a b c d : BitVec 64) : a ++ b = c ++ d ↔ a = c ∧ b = d := by
  constructor
  · intro same
    exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (BitVec.extractLsb' 64 64) same,
      by simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (BitVec.extractLsb' 0 64) same⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every native comparison reads both words before reducing their differences. -/
theorem compare_words (expectedHigh expectedLow suppliedHigh suppliedLow : BitVec 64) :
    ((expectedHigh ^^^ suppliedHigh) ||| (expectedLow ^^^ suppliedLow)) = 0#64 ↔
      expectedHigh ++ expectedLow = suppliedHigh ++ suppliedLow := by
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff, append_words_eq]

theorem tagMatches_iff_compare (schedule : AES128Schedule) (iv : GcmIv) (sealed associated : ByteArray)
    (h : 16 ≤ sealed.size) (expectedHigh expectedLow suppliedHigh suppliedLow : BitVec 64)
    (expected : expectedHigh ++ expectedLow =
      gcmBlockValue (gcmTag schedule iv associated (gcmEncryptedPayload sealed)))
    (actual : suppliedHigh ++ suppliedLow = gcmBlockValue (suppliedTag sealed h)) :
    gcmTagMatches schedule iv sealed associated ↔
      ((expectedHigh ^^^ suppliedHigh) ||| (expectedLow ^^^ suppliedLow)) = 0#64 := by
  rw [compare_words, expected, actual, tagMatches_iff_block schedule iv sealed associated h]
  constructor
  · intro valid
    exact congrArg gcmBlockValue valid.symm
  · intro valid
    exact tagBlock_injective valid.symm

private theorem compare_little_endian_words (expectedFirst expectedSecond first second : BitVec 64) :
    ((expectedFirst ^^^ first) ||| (expectedSecond ^^^ second)) = 0#64 ↔
      (Arm64.rev64 expectedFirst ++ Arm64.rev64 expectedSecond) = (Arm64.rev64 first ++ Arm64.rev64 second) := by
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff, BitVec.xor_eq_zero_iff, append_words_eq]
  have twice (a : BitVec 64) : Arm64.rev64 (Arm64.rev64 a) = a := by
    unfold Arm64.rev64
    bv_kernel
  have same (a b : BitVec 64) : a = b ↔ Arm64.rev64 a = Arm64.rev64 b := by
    constructor
    · exact congrArg Arm64.rev64
    · intro reversed
      simpa only [twice] using congrArg Arm64.rev64 reversed
  exact and_congr (same expectedFirst first) (same expectedSecond second)

theorem tagMatches_iff_native_words (schedule : AES128Schedule) (iv : GcmIv) (sealed associated : ByteArray)
    (h : 16 ≤ sealed.size) (expectedFirst expectedSecond first second : BitVec 64)
    (expected : Arm64.rev64 expectedFirst ++ Arm64.rev64 expectedSecond =
      gcmBlockValue (gcmTag schedule iv associated (gcmEncryptedPayload sealed)))
    (actual : Arm64.rev64 first ++ Arm64.rev64 second = gcmBlockValue (suppliedTag sealed h)) :
    gcmTagMatches schedule iv sealed associated ↔ ((expectedFirst ^^^ first) ||| (expectedSecond ^^^ second)) = 0#64 := by
  rw [compare_little_endian_words, ← compare_words, ← tagMatches_iff_compare schedule iv sealed associated h
    (Arm64.rev64 expectedFirst) (Arm64.rev64 expectedSecond) (Arm64.rev64 first) (Arm64.rev64 second) expected actual]

end Crypto.AES128GCMAD
