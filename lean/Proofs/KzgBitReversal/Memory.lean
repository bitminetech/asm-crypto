import Proofs.KzgBitReversal.Layout
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.KzgBitReversal

open Crypto.ARM64.Imported (write64_byte read8_write64_outside_ne)
open Crypto.HMACSHA256.ARM64 (read64_byte)

def exchangeWord (m : Arm64.Memory) (a b : Address) : Arm64.Memory :=
  (m.write64 a (m.read64 b)).write64 b (m.read64 a)

theorem exchange_word_left (m : Arm64.Memory) (a b : Address)
    (disjoint : ∀ i j : Fin 8, a + BitVec.ofNat 64 i.val ≠ b + BitVec.ofNat 64 j.val)
    (i : Fin 8) :
    (exchangeWord m a b).read8 (a + BitVec.ofNat 64 i.val) = m.read8 (b + BitVec.ofNat 64 i.val) := by
  rw [exchangeWord, read8_write64_outside_ne _ _ _ _ (disjoint i), write64_byte, read64_byte]

theorem exchange_word_right (m : Arm64.Memory) (a b : Address) (i : Fin 8) :
    (exchangeWord m a b).read8 (b + BitVec.ofNat 64 i.val) = m.read8 (a + BitVec.ofNat 64 i.val) := by
  rw [exchangeWord, write64_byte, read64_byte]

theorem exchange_word_outside (m : Arm64.Memory) (a b p : Address)
    (left : ∀ i : Fin 8, p ≠ a + BitVec.ofNat 64 i.val)
    (right : ∀ i : Fin 8, p ≠ b + BitVec.ofNat 64 i.val) :
    (exchangeWord m a b).read8 p = m.read8 p := by
  rw [exchangeWord, read8_write64_outside_ne _ _ _ _ right, read8_write64_outside_ne _ _ _ _ left]

theorem address_next {base : Address} {bits stride : Nat} (i : Index bits)
    (start delta : Nat) (fits : start + delta < stride) :
    address base i ⟨start + delta, fits⟩ =
      base + BitVec.ofNat 64 (i.val * stride + start) + BitVec.ofNat 64 delta := by
  simp only [address, offset, Nat.add_assoc, BitVec.ofNat_add, BitVec.add_assoc]

theorem word_rows_disjoint {base : Address} {bits stride : Nat}
    (fits : 2 ^ bits * stride ≤ 2 ^ 64) {i j : Index bits} (different : i ≠ j)
    (start : Nat) (inside : start + 8 ≤ stride) (a b : Fin 8) :
    base + BitVec.ofNat 64 (i.val * stride + start) + BitVec.ofNat 64 a.val ≠
      base + BitVec.ofNat 64 (j.val * stride + start) + BitVec.ofNat 64 b.val := by
  rw [← address_next i start a.val (by omega), ← address_next j start b.val (by omega)]
  exact fun equal => different (address_injective fits equal).1

def exchangeAt {bits : Nat} (m : Arm64.Memory) (base : Address) (stride : Nat)
    (i j : Index bits) (start : Nat) : Arm64.Memory :=
  exchangeWord m (base + BitVec.ofNat 64 (i.val * stride + start))
    (base + BitVec.ofNat 64 (j.val * stride + start))

theorem exchange_at_byte {bits stride : Nat} (base : Address) (m : Arm64.Memory)
    (fits : 2 ^ bits * stride ≤ 2 ^ 64) (i j : Index bits) (different : i ≠ j)
    (start : Nat) (inside : start + 8 ≤ stride) (row : Index bits) (byte : Fin stride) :
    (exchangeAt m base stride i j start).read8 (address base row byte) =
      if start ≤ byte.val ∧ byte.val < start + 8 then
        if row = i then m.read8 (address base j byte)
        else if row = j then m.read8 (address base i byte)
        else m.read8 (address base row byte)
      else m.read8 (address base row byte) := by
  classical
  have away (target : Index bits)
      (outside : row ≠ target ∨ ¬(start ≤ byte.val ∧ byte.val < start + 8)) (a : Fin 8) :
      address base row byte ≠
        base + BitVec.ofNat 64 (target.val * stride + start) + BitVec.ofNat 64 a.val := by
    rw [← address_next target start a.val (by have := a.isLt; omega)]
    intro equal
    obtain ⟨same, position⟩ := address_injective fits equal
    have valEq := congrArg Fin.val position
    rcases outside with distinct | range
    · exact distinct same
    · exact range (by have := a.isLt; dsimp at valEq; omega)
  by_cases insideByte : start ≤ byte.val ∧ byte.val < start + 8
  · let delta : Fin 8 := ⟨byte.val - start, by omega⟩
    have position (target : Index bits) :
        address base target byte =
          base + BitVec.ofNat 64 (target.val * stride + start) + BitVec.ofNat 64 delta.val := by
      have h : (⟨start + delta.val, by dsimp [delta]; omega⟩ : Fin stride) = byte :=
        Fin.ext (by dsimp [delta]; omega)
      rw [← address_next target start delta.val (by dsimp [delta]; omega), h]
    by_cases first : row = i
    · subst row
      simp only [insideByte, if_true]
      rw [position i, position j]
      exact exchange_word_left _ _ _ (word_rows_disjoint fits different start inside) delta
    · by_cases second : row = j
      · subst row
        simp only [insideByte, first, if_true, if_false]
        rw [position i, position j]
        exact exchange_word_right _ _ _ delta
      · simpa only [insideByte, first, second, if_true, if_false, exchangeAt] using
          exchange_word_outside m _ _ _ (away i (Or.inl first)) (away j (Or.inl second))
  · simpa only [insideByte, if_false, exchangeAt] using
      exchange_word_outside m _ _ _ (away i (Or.inr insideByte)) (away j (Or.inr insideByte))

def exchangePrefix {bits : Nat} (base : Address) (stride : Nat) (i j : Index bits) :
    Nat → Arm64.Memory → Arm64.Memory
  | 0, m => m
  | words + 1, m => exchangeAt (exchangePrefix base stride i j words m) base stride i j (8 * words)

theorem exchange_prefix_byte {bits stride : Nat} (base : Address) (m : Arm64.Memory)
    (fits : 2 ^ bits * stride ≤ 2 ^ 64) (i j : Index bits) (different : i ≠ j)
    (words : Nat) (inside : 8 * words ≤ stride) (row : Index bits) (byte : Fin stride) :
    (exchangePrefix base stride i j words m).read8 (address base row byte) =
      if byte.val < 8 * words then
        if row = i then m.read8 (address base j byte)
        else if row = j then m.read8 (address base i byte)
        else m.read8 (address base row byte)
      else m.read8 (address base row byte) := by
  induction words generalizing row with
  | zero => simp [exchangePrefix]
  | succ words ih =>
    rw [exchangePrefix, exchange_at_byte base _ fits i j different (8 * words) (by omega)]
    by_cases earlier : byte.val < 8 * words
    · have outside : ¬(8 * words ≤ byte.val ∧ byte.val < 8 * words + 8) := by omega
      have inside' : byte.val < 8 * (words + 1) := by omega
      rw [if_neg outside, if_pos inside', ih (by omega), if_pos earlier]
    · by_cases current : byte.val < 8 * (words + 1)
      · have inWord : 8 * words ≤ byte.val ∧ byte.val < 8 * words + 8 := by omega
        rw [if_pos inWord, if_pos current, ih (by omega), ih (by omega), ih (by omega)]
        simp only [earlier, if_false]
      · have outside : ¬(8 * words ≤ byte.val ∧ byte.val < 8 * words + 8) := by omega
        rw [if_neg outside, if_neg current, ih (by omega), if_neg earlier]

def visitMemory (base : Address) (stride : Nat) {bits : Nat}
    (i : Index bits) (m : Arm64.Memory) : Arm64.Memory :=
  if i.val < (reversed bits i).val then
    exchangePrefix base stride i (reversed bits i) (stride / 8) m
  else m

theorem visit_memory_entries {bits stride : Nat} (base : Address) (m : Arm64.Memory)
    (fits : 2 ^ bits * stride ≤ 2 ^ 64) (whole : stride % 8 = 0) (i : Index bits) :
    entries (stride := stride) base (visitMemory base stride i m).read8 =
      visit i (entries (stride := stride) base m.read8) := by
  by_cases swaps : i.val < (reversed bits i).val
  · have different : i ≠ reversed bits i := fun he => (Nat.ne_of_lt swaps) (congrArg Fin.val he)
    funext row byte
    have fitsByte : byte.val < 8 * (stride / 8) := by have := byte.isLt; omega
    simp only [visit, visitMemory, swaps, if_true]
    simpa only [entries, swap, fitsByte, if_true, ite_apply] using
      exchange_prefix_byte base m fits i (reversed bits i) different (stride / 8) (by omega) row byte
  · simp [visit, visitMemory, swaps]

def permuteMemory (base : Address) (bits stride : Nat) (m : Arm64.Memory) :
    Nat → Arm64.Memory
  | 0 => m
  | i + 1 =>
    if inRange : i < 2 ^ bits then visitMemory base stride ⟨i, inRange⟩ (permuteMemory base bits stride m i)
    else permuteMemory base bits stride m i

theorem permute_memory_entries {bits stride : Nat} (base : Address) (m : Arm64.Memory)
    (fits : 2 ^ bits * stride ≤ 2 ^ 64) (whole : stride % 8 = 0) (count : Nat) :
    entries (bits := bits) (stride := stride) base (permuteMemory base bits stride m count).read8 =
      runPrefix (entries (stride := stride) base m.read8) count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    simp only [permuteMemory, runPrefix]
    by_cases inRange : count < 2 ^ bits
    · rw [dif_pos inRange, dif_pos inRange, visit_memory_entries base _ fits whole, ih]
    · rw [dif_neg inRange, dif_neg inRange, ih]

theorem permute_memory_correct {bits stride : Nat} (base : Address) (m : Arm64.Memory)
    (fits : 2 ^ bits * stride ≤ 2 ^ 64) (whole : stride % 8 = 0) (i : Index bits) (j : Fin stride) :
    (permuteMemory base bits stride m (2 ^ bits)).read8 (address base i j) =
      m.read8 (address base (reversed bits i) j) :=
  addressed_permutation (permute_memory_entries base m fits whole (2 ^ bits)) i j

end Crypto.KzgBitReversal
