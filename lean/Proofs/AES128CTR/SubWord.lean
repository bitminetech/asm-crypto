import Proofs.AES128CTR.Cipher
import Proofs.AES128CTR.KeySchedule

namespace Crypto.AES128CTR

open EthLib.Cryptography.Aes (Block Word subBytes subWord)

private def firstWord (block : Block) : Word :=
  Vector.ofFn fun i : Fin 4 => block[i.val]'(by have := i.isLt; omega)

private theorem firstWord_bytes (words : Words) :
    firstWord (blockInWords words 0) = wordBytes ((words 0).setWidth 32) := by
  apply Vector.ext
  intro i hi
  have bound : 8 * i + 8 ≤ 32 := by omega
  simp only [firstWord, blockInWords, wordBytes, Vector.getElem_ofFn, Fin.val_zero, Nat.mul_zero, Nat.zero_add,
    BitVec.extractLsb'_setWidth_of_le bound]
  let group : Fin 8 := ⟨i / 8, by omega⟩
  change UInt8.ofBitVec ((words group).extractLsb' (8 * (i % 8)) 8) =
    UInt8.ofBitVec ((words 0).extractLsb' (8 * i) 8)
  have first : group = 0 := Fin.ext (Nat.div_eq_of_lt (by omega))
  rw [first, Nat.mod_eq_of_lt (by omega : i < 8)]

theorem wordBytes_injective : Function.Injective wordBytes := by
  intro a b eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  let byte : Fin 4 := ⟨i / 8, by omega⟩
  have offset : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have lane := congrArg (fun bytes : Word => (bytes[byte.val]).toBitVec.getLsbD (i % 8)) eq
  have atBit : i = 8 * byte.val + i % 8 := by dsimp [byte]; omega
  simp only [wordBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec, BitVec.getLsbD_extractLsb',
    offset, decide_true, Bool.true_and] at lane
  rw [atBit]
  exact lane

/-- The low 32 bits after the bitslice, S-box, and inverse bitslice calls implement SubWord. -/
theorem firstWord_substitute (words : Words) :
    ((unbitslice (substitute (bitslice words))) 0).setWidth 32 = subWord32 ((words 0).setWidth 32) := by
  apply wordBytes_injective
  rw [← firstWord_bytes, wordBytes_subWord32, ← firstWord_bytes, ← blockInPlanes_bitslice,
    bitslice_unbitslice, blockInPlanes_substitute, blockInPlanes_bitslice]
  apply Vector.ext
  intro i hi
  simp only [firstWord, subBytes, subWord, Vector.getElem_ofFn, Vector.getElem_map]

end Crypto.AES128CTR
