import Proofs.ARM64.SHABlock
import Proofs.ARM64.ImportedReferenceLayout

namespace Crypto.ARM64.SHA

open Crypto.ARM64.Imported (memoryBlock reverseWord)
open Crypto.Reference.WordModel
open EthLib.Cryptography.Hash.Sha256

theorem read_quad_as_words (m : Arm64.Memory) (a : BitVec 64) :
    m.readSimdSized .Q128 a =
      pack4 (m.read32 a) (m.read32 (a + 4)) (m.read32 (a + 8)) (m.read32 (a + 12)) := by
  simp only [Arm64.Memory.readSimdSized, Arm64.Memory.read128, Arm64.Memory.read64,
    Arm64.Memory.read32, pack4, BitVec.add_assoc]
  simp only [BitVec.add_zero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat' rw [BitVec.getLsbD_append]
  interval_cases i <;> simp (config := { decide := true })

private theorem swap_word (word : Word) : swap32 word = reverseWord word := by
  unfold swap32 reverseWord Arm64.rev32_64
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  repeat' first | rw [BitVec.getLsbD_append] | rw [BitVec.getLsbD_setWidth] | rw [BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp (config := { decide := true })

private theorem swap_words (a b c d : Word) :
    swapBlockLanes (pack4 a b c d) =
      pack4 (reverseWord a) (reverseWord b) (reverseWord c) (reverseWord d) := by
  obtain ⟨l0, l1, l2, l3⟩ := four_lanes a b c d
  simp only [swapBlockLanes, l0, l1, l2, l3, swap_word]

private theorem memory_message_word (m : Arm64.Memory) (base : BitVec 64) (i : Nat) (range : i < 16) :
    Spec.messageWord (memoryBlock m base) i = reverseWord (m.read32 (base + BitVec.ofNat 64 (4 * i))) := by
  rw [Spec.messageWord, dif_pos range]
  simp only [memoryBlock, Vector.getElem_ofFn]

private theorem group_address (base : BitVec 64) (g j : Nat) :
    base + BitVec.ofNat 64 (4 * (4 * g + j)) =
      base + BitVec.ofNat 64 (16 * g) + BitVec.ofNat 64 (4 * j) := by
  have offset : 4 * (4 * g + j) = 16 * g + 4 * j := by omega
  rw [offset, BitVec.ofNat_add, BitVec.add_assoc]

theorem memory_block_group (m : Arm64.Memory) (base : BitVec 64) (group : Fin 4) :
    swapBlockLanes (m.readSimdSized .Q128 (base + BitVec.ofNat 64 (16 * group.val))) =
      scheduleGroup (memoryBlock m base) (4 * group.val) := by
  let g := group.val
  have bound := group.isLt
  have slot (j : Nat) (small : j < 4) :
      Spec.messageWord (memoryBlock m base) (4 * g + j) =
        reverseWord (m.read32 (base + BitVec.ofNat 64 (16 * g) + BitVec.ofNat 64 (4 * j))) :=
    (memory_message_word m base (4 * g + j) (by omega)).trans
      (congrArg (fun addr => reverseWord (m.read32 addr)) (group_address base g j))
  have first : Spec.messageWord (memoryBlock m base) (4 * g) =
      reverseWord (m.read32 (base + BitVec.ofNat 64 (16 * g))) := by
    have sum (a : BitVec 64) : a + BitVec.ofNat 64 (4 * 0) = a := BitVec.add_zero a
    simpa only [Nat.add_zero, sum] using slot 0 (by decide)
  have w1 := slot 1 (by decide)
  have w2 := slot 2 (by decide)
  have w3 := slot 3 (by decide)
  change swapBlockLanes (m.readSimdSized .Q128 (base + BitVec.ofNat 64 (16 * g))) =
    pack4 (Spec.messageWord (memoryBlock m base) (4 * g))
      (Spec.messageWord (memoryBlock m base) (4 * g + 1))
      (Spec.messageWord (memoryBlock m base) (4 * g + 2))
      (Spec.messageWord (memoryBlock m base) (4 * g + 3))
  rw [read_quad_as_words, swap_words, first, w1, w2, w3]
  rfl

end Crypto.ARM64.SHA
