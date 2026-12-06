import Reference.SHA512PaddingLayout
import Proofs.SHA512Block.Endian
import Proofs.SHA512OneShot.RISCV64MessageInput
import Proofs.SHA512OneShot.MemoryOctets

namespace Crypto.SHA512OneShot

open Crypto.Reference.SHA512Digest
open Crypto.Reference.SHA512Block (Word Block)
open Crypto.SHA512Block (wellOrderedBytes)
open Crypto.SHA512Block.RISCV64 (wordOffset messageWord)
open EthLib.Base.ByteOrder (ofBE toBE)

def blockFromBytes (memory : Arm64.Memory) (p : Word) : Block :=
  Vector.ofFn (fun i : Fin 16 => BitVec.ofNat 64 (ofBE (wellOrderedBytes memory (p + wordOffset i.val))))

theorem readBlock_fromOctets (memory : Arm64.Memory) (p : Word) (bytes : Array UInt8) (start : Nat)
    (fits : start + 128 ≤ bytes.size)
    (values : ∀ j < 128, UInt8.ofBitVec (memory.read8 (p + BitVec.ofNat 64 j)) = bytes[start + j]!) :
    blockFromBytes memory p = blockAt bytes start := by
  apply Vector.ext
  intro i hi
  rw [blockFromBytes, Vector.getElem_ofFn, wellOrderedBytes, ← inputOctets]
  exact Crypto.SHA512OneShot.RISCV64.blockWords memory p bytes start fits values ⟨i, hi⟩

theorem firstPad_fromOctets (memory : Arm64.Memory) (p : Word) (message : Array UInt8)
    (long : 112 ≤ message.size % 128)
    (tail : ∀ j < message.size % 128, UInt8.ofBitVec (memory.read8 (p + BitVec.ofNat 64 j)) =
      message[message.size / 128 * 128 + j]!)
    (mark : memory.read8 (p + BitVec.ofNat 64 (message.size % 128)) = 128#8)
    (zeros : ∀ j, message.size % 128 < j → j < 128 → memory.read8 (p + BitVec.ofNat 64 j) = 0#8) :
    blockFromBytes memory p = firstPadBlock message := by
  have full : (paddedRemainder message).size = 256 := by
    rw [padding_size, finalBlockCount, if_neg (by omega)]
  have limit : lengthOffset message = 240 := by
    rw [lengthOffset, finalBlockCount, if_neg (by omega)]
  unfold firstPadBlock
  apply readBlock_fromOctets _ _ _ 0 (by rw [full]; decide)
  intro j fits
  rw [Nat.zero_add]
  by_cases part : j < message.size % 128
  · have present : j < (remainder message).size := by rwa [remainder_size]
    rw [tail j part, padding_tailByte message j present, remainder_byte message j present]
  by_cases here : j = message.size % 128
  · subst j
    rw [mark, ← remainder_size message, padding_markerByte]
    rfl
  · rw [zeros j (by omega) fits, padding_zeroByte _ _ (by rw [remainder_size]; omega) (by omega)]
    rfl

theorem lastPad_fromOctets (memory : Arm64.Memory) (p : Word) (message : Array UInt8)
    (short : message.size % 128 < 112 →
      (∀ j < message.size % 128, UInt8.ofBitVec (memory.read8 (p + BitVec.ofNat 64 j)) =
        message[message.size / 128 * 128 + j]!) ∧
      memory.read8 (p + BitVec.ofNat 64 (message.size % 128)) = 128#8 ∧
      ∀ j, message.size % 128 < j → j < 112 → memory.read8 (p + BitVec.ofNat 64 j) = 0#8)
    (long : 112 ≤ message.size % 128 → ∀ j < 112, memory.read8 (p + BitVec.ofNat 64 j) = 0#8)
    (length : ∀ i : Fin 16, UInt8.ofBitVec (memory.read8 (p + BitVec.ofNat 64 (112 + i.val))) =
      (toBE 16 (8 * message.size)).get i) :
    blockFromBytes memory p = lastPadBlock message := by
  let start := if message.size % 128 < 112 then 0 else 128
  have hint : start + 112 = lengthOffset message := by
    unfold start lengthOffset finalBlockCount
    split <;> decide
  have fit : start + 128 ≤ (paddedRemainder message).size := by
    rw [padding_size]
    unfold start finalBlockCount
    split <;> decide
  unfold lastPadBlock
  apply readBlock_fromOctets _ _ _ start fit
  intro j jFit
  by_cases body : j < 112
  · by_cases small : message.size % 128 < 112
    · obtain ⟨tail, mark, zero⟩ := short small
      have begin : start = 0 := if_pos small
      rw [begin, Nat.zero_add]
      by_cases part : j < message.size % 128
      · have present : j < (remainder message).size := by rwa [remainder_size]
        rw [tail j part, padding_tailByte message j present, remainder_byte message j present]
      by_cases here : j = message.size % 128
      · subst j
        rw [mark, ← remainder_size message, padding_markerByte]
        rfl
      · rw [zero _ (by omega) body, padding_zeroByte _ _ (by rw [remainder_size]; omega)
          (by rw [← hint, begin]; omega)]
        rfl
    · have wide : start = 128 := if_neg small
      have after : (remainder message).size < start + j := by
        rw [remainder_size, wide]
        have bound := Nat.mod_lt message.size (by decide : 0 < 128)
        omega
      rw [long (by omega) j body, padding_zeroByte _ _ after (by rw [← hint]; omega)]
      rfl
  · let index : Fin 16 := ⟨j - 112, by omega⟩
    have pos : 112 + index.val = j := by dsimp [index]; omega
    rw [← pos, length index, ← Nat.add_assoc, hint, padding_lengthByte]

end Crypto.SHA512OneShot
