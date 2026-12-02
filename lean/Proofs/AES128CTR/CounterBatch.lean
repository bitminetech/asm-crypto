import Proofs.AES128CTR.Cipher
import Proofs.AES128CTR.CounterEncoding
import Proofs.AES128CTR.Keystream

namespace Crypto.AES128CTR

open Crypto.Reference (AES128Schedule CTRIncrement)
open EthLib.Cryptography.Aes (cipher roundKey inc)

def batchWords (counter : CounterWords) (mode : CTRIncrement) : Words := fun group =>
  let c := Nat.repeat (fun c => CounterWords.advance c mode) (group.val / 2) counter
  Arm64.rev64 (if group.val % 2 = 0 then c.high else c.low)

theorem batchWords_block (counter : CounterWords) (mode : CTRIncrement) (block : Fin 4) :
    blockInWords (batchWords counter mode) block = Nat.repeat (inc mode.width) block.val counter.block := by
  rw [← CounterWords.repeat_block]
  let c := Nat.repeat (fun c => CounterWords.advance c mode) block.val counter
  apply Vector.toList_inj.mp
  change (blockInWords (batchWords counter mode) block).toList = c.block.toList
  rw [CounterWords.block_words]
  apply List.ext_getElem
  · simp
  intro i source target
  have hi : i < 16 := by simpa using source
  let group : Fin 8 := ⟨(16 * block.val + i) / 8, by have := block.isLt; omega⟩
  let byte : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
  have blockIndex : group.val / 2 = block.val := by dsimp [group]; omega
  have byteIndex : (16 * block.val + i) % 8 = byte.val := by dsimp [byte]; omega
  have half : group.val % 2 = i / 8 := by dsimp [group]; omega
  simp only [Vector.getElem_toList, blockInWords, Vector.getElem_ofFn]
  change UInt8.ofBitVec (((batchWords counter mode) group).extractLsb' (8 * ((16 * block.val + i) % 8)) 8) = _
  rw [byteIndex]
  simp only [batchWords, blockIndex, half]
  by_cases first : i < 8
  · rw [List.getElem_append_left (by simpa using first)]
    have h : i / 8 = 0 := by omega
    simp only [h, if_true, bigEndianWord_byte, Vector.getElem_toList]
    have index : byte.val = i := Nat.mod_eq_of_lt first
    congr 1
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt first)]
    have h : i / 8 = 1 := by omega
    have index : byte.val = i - 8 := by dsimp [byte]; omega
    simp only [h, Nat.one_ne_zero, if_false, bigEndianWord_byte, Vector.getElem_toList]
    simp [index]
    rfl

def batchEncryption (keys : Fin 11 → Planes 64) (counter : CounterWords) (mode : CTRIncrement) : Words :=
  encryptWords keys (batchWords counter mode)

theorem batchEncryption_block (keys : Fin 11 → Planes 64) (schedule : AES128Schedule)
    (counter : CounterWords) (mode : CTRIncrement) (block : Fin 4)
    (representation : ∀ i : Fin 11, blockInPlanes (keys i) block = roundKey (Nr := 10) schedule i.val (by omega)) :
    blockInWords (batchEncryption keys counter mode) block =
      cipher 10 schedule (Nat.repeat (inc mode.width) block.val counter.block) := by
  rw [batchEncryption, encryptWords_block keys schedule _ block representation, batchWords_block]

end Crypto.AES128CTR
