import Proofs.X86_64.SHAPaddingSuffix
import Proofs.X86_64.SHAPreparedCall

namespace Crypto.X86_64.SHA

open X86 EthLib.Cryptography.Hash.Sha256
open Crypto.Reference.ByteLayout
open Crypto.ARM64.Imported (lengthOffset lengthOffset_bounds paddingBlockCount paddingBlockCount_bytes
  paddingBlockCount_bounds padded_tail_length_start padded_tail_size count_length_bits reference_length_byte)

theorem padding_byte_reference (s : Cpu) (data : ByteArray)
    (count : (s.regs.get .rcx).toNat = data.size)
    (tail : ∀ i : Fin 128, s.mem.read (padBase s + BitVec.ofNat 64 i.val) =
      if i.val < data.size % 64 then (data.get! (data.size / 64 * 64 + i.val)).toBitVec else 0)
    (i : Fin (64 * paddingBlockCount data)) :
    (suffixMemory s (data.size % 64)).read (padBase s + BitVec.ofNat 64 i.val) =
      ((implPaddedBytes data).get! (64 * (data.size / 64) + i.val)).toBitVec := by
  let r := data.size % 64
  have hr : r < 64 := Nat.mod_lt _ (by decide)
  have hi : i.val < lengthOffset r + 8 := by rw [← paddingBlockCount_bytes]; exact i.isLt
  have h128 : i.val < 128 := by have := (paddingBlockCount_bounds data).2; have := i.isLt; omega
  have hbound := lengthOffset_bounds r hr
  have position : data.size + 1 + zerosCount data = data.size / 64 * 64 + lengthOffset r :=
    padded_tail_length_start data
  have valid : data.size / 64 * 64 + i.val < (implPaddedBytes data).size := by
    rw [padded_tail_size]
    change data.size / 64 * 64 + i.val < data.size / 64 * 64 + lengthOffset r + 8
    omega
  rw [show 64 * (data.size / 64) + i.val = data.size / 64 * 64 + i.val by omega,
    get!_implPaddedBytes_eq data _ valid]
  rw [show (suffixMemory s r).read (padBase s + BitVec.ofNat 64 i.val) =
      _ from suffix_byte s r hr ⟨i.val, h128⟩]
  have full : data.size / 64 * 64 + r = data.size := by dsimp [r]; omega
  by_cases before : i.val < r
  · rw [if_pos (show data.size / 64 * 64 + i.val < data.size by omega),
      if_neg (show ¬ (lengthOffset r ≤ i.val ∧ i.val < lengthOffset r + 8) by omega),
      if_neg (show i.val ≠ r by omega), tail ⟨i.val,h128⟩, if_pos before]
  · rw [if_neg (show ¬ (data.size / 64 * 64 + i.val < data.size) by omega)]
    by_cases atMarker : i.val = r
    · rw [if_pos (show data.size / 64 * 64 + i.val = data.size by omega),
        if_neg (show ¬ (lengthOffset r ≤ i.val ∧ i.val < lengthOffset r + 8) by omega), if_pos atMarker]
      rfl
    · rw [if_neg (show data.size / 64 * 64 + i.val ≠ data.size by omega), if_neg atMarker]
      by_cases zero : i.val < lengthOffset r
      · rw [if_neg (show ¬ (lengthOffset r ≤ i.val ∧ i.val < lengthOffset r + 8) by omega),
          if_pos (show data.size / 64 * 64 + i.val < data.size + 1 + zerosCount data by omega),
          tail ⟨i.val,h128⟩, if_neg before]
        rfl
      · rw [if_pos (show lengthOffset r ≤ i.val ∧ i.val < lengthOffset r + 8 by omega),
          if_neg (show ¬ (data.size / 64 * 64 + i.val < data.size + 1 + zerosCount data) by omega)]
        have diff : data.size / 64 * 64 + i.val - (data.size + 1 + zerosCount data) = i.val - lengthOffset r := by
          omega
        have bits := count_length_bits (s.regs.get .rcx)
        rw [count] at bits
        rw [diff, ← bits]
        exact (reference_length_byte _ ⟨i.val - lengthOffset r, by omega⟩).symm

end Crypto.X86_64.SHA
