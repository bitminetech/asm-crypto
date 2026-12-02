import Proofs.AES128CTR.Counter
import Proofs.HMACSHA256.ARM64Memory
import Proofs.ARM64.ImportedPaddingFinish

namespace Crypto.AES128CTR

open EthLib.Base.ByteOrder (toBE getElem_toBE toList_toBE_add toBE_mod)
open Crypto.HMACSHA256.ARM64 (read64_byte)
open Crypto.ARM64.Imported (rev64_byte)

theorem CounterWords.block_words (counter : CounterWords) :
    counter.block.toList = (toBE 8 counter.high.toNat).toList ++ (toBE 8 counter.low.toNat).toList := by
  change (toBE (8 + 8) counter.value).toList = _
  have width : 256 ^ 8 = 2 ^ 64 := by decide
  have bound := counter.low.isLt
  have high : counter.value / 256 ^ 8 = counter.high.toNat := by
    rw [width]
    unfold CounterWords.value
    omega
  have low : counter.value % 256 ^ 8 = counter.low.toNat := by
    rw [width]
    unfold CounterWords.value
    omega
  rw [toList_toBE_add, high, ← toBE_mod 8 counter.value, low]

theorem bigEndianWord_byte (value : BitVec 64) (byte : Fin 8) :
    UInt8.ofBitVec ((Arm64.rev64 value).extractLsb' (8 * byte.val) 8) =
      (toBE 8 value.toNat)[byte.val] := by
  rw [rev64_byte, getElem_toBE]
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  have power : (256 : Nat) ^ (7 - byte.val) = 2 ^ (8 * (7 - byte.val)) := by rw [Nat.pow_mul]
  change (value.toNat >>> (8 * (7 - byte.val))) % 256 =
    (value.toNat / 256 ^ (7 - byte.val) % 256) % 256
  rw [Nat.mod_mod, power, Nat.shiftRight_eq_div_pow]

theorem readBigEndianWord_byte (m : Arm64.Memory) (address : BitVec 64) (byte : Fin 8) :
    (toBE 8 (Arm64.rev64 (m.read64 address)).toNat)[byte.val] =
      UInt8.ofBitVec (m.read8 (address + BitVec.ofNat 64 byte.val)) := by
  let word := m.read64 address
  let reversed := Arm64.rev64 word
  let index : Fin 8 := ⟨7 - byte.val, by omega⟩
  have original : 7 - index.val = byte.val := by have := byte.isLt; dsimp [index]; omega
  have extraction := rev64_byte word index
  rw [original, read64_byte m address byte] at extraction
  rw [getElem_toBE, ← extraction]
  apply UInt8.toBitVec_inj.mp
  have power : (256 : Nat) ^ (7 - byte.val) = 2 ^ (8 * (7 - byte.val)) := by rw [Nat.pow_mul]
  apply BitVec.eq_of_toNat_eq
  change (reversed.toNat / 256 ^ (7 - byte.val) % 256) % 256 =
    (reversed.toNat >>> (8 * (7 - byte.val))) % 256
  rw [Nat.mod_mod, power, Nat.shiftRight_eq_div_pow]

def readCounter (m : Arm64.Memory) (address : BitVec 64) : CounterWords :=
  ⟨Arm64.rev64 (m.read64 address), Arm64.rev64 (m.read64 (address + 8#64))⟩

theorem readCounter_block (m : Arm64.Memory) (address : BitVec 64) :
    (readCounter m address).block = Vector.ofFn (fun i : Fin 16 =>
      UInt8.ofBitVec (m.read8 (address + BitVec.ofNat 64 i.val))) := by
  apply Vector.toList_inj.mp
  rw [CounterWords.block_words]
  apply List.ext_getElem
  · simp
  intro i source target
  have bound : i < 16 := by simpa using target
  by_cases first : i < 8
  · rw [List.getElem_append_left (by simpa using first)]
    simpa [readCounter] using readBigEndianWord_byte m address ⟨i, first⟩
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt first)]
    have byte := readBigEndianWord_byte m (address + 8#64) ⟨i - 8, by omega⟩
    have index : (8 : Nat) + (i - 8) = i := by omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, index] at byte
    simpa [readCounter] using byte

end Crypto.AES128CTR
