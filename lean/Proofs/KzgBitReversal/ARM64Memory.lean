import Proofs.KzgBitReversal.ARM64Effects
import Proofs.KzgBitReversal.Memory

namespace Crypto.KzgBitReversal.ARM64

open Crypto.ARM64.Imported (write64_byte read8_write64_outside_ne)
open Crypto.HMACSHA256.ARM64 (read64_byte)

theorem exchange_pair_byte {bits stride : Nat} (base : Address) (m : Arm64.Memory)
    (fits : 2 ^ bits * stride ≤ 2 ^ 64) (i j : Index bits) (different : i ≠ j)
    (start : Nat) (inside : start + 16 ≤ stride) (row : Index bits) (byte : Fin stride) :
    (exchanged m (base + BitVec.ofNat 64 (i.val * stride + start))
      (base + BitVec.ofNat 64 (j.val * stride + start))).read8 (address base row byte) =
      if start ≤ byte.val ∧ byte.val < start + 16 then
        if row = i then m.read8 (address base j byte)
        else if row = j then m.read8 (address base i byte)
        else m.read8 (address base row byte)
      else m.read8 (address base row byte) := by
  classical
  let left := base + BitVec.ofNat 64 (i.val * stride + start)
  let right := base + BitVec.ofNat 64 (j.val * stride + start)
  have low (target : Index bits) (a : Fin 8) :
      address (stride := stride) base target ⟨start + a.val, by have := a.isLt; omega⟩ =
        base + BitVec.ofNat 64 (target.val * stride + start) + BitVec.ofNat 64 a.val :=
    address_next (stride := stride) target start a.val (by have := a.isLt; omega)
  have high (target : Index bits) (a : Fin 8) :
      address (stride := stride) base target ⟨start + 8 + a.val, by have := a.isLt; omega⟩ =
        base + BitVec.ofNat 64 (target.val * stride + start) + 8 + BitVec.ofNat 64 a.val := by
    have args : (⟨start + 8 + a.val, by have := a.isLt; omega⟩ : Fin stride) =
        ⟨start + (8 + a.val), by have := a.isLt; omega⟩ := Fin.ext (Nat.add_assoc ..)
    rw [args, address_next (stride := stride) target start (8 + a.val) (by have := a.isLt; omega)]
    simp only [BitVec.ofNat_add, BitVec.add_assoc]
    rfl
  have otherLow (target : Index bits)
      (apart : row ≠ target ∨ ¬(start ≤ byte.val ∧ byte.val < start + 8)) (a : Fin 8) :
      address base row byte ≠
        base + BitVec.ofNat 64 (target.val * stride + start) + BitVec.ofNat 64 a.val := by
    rw [← low target a]
    intro equal
    obtain ⟨same, position⟩ := address_injective fits equal
    have valEq := congrArg Fin.val position
    rcases apart with distinct | range
    · exact distinct same
    · exact range (by have := a.isLt; dsimp at valEq; omega)
  have otherHigh (target : Index bits)
      (apart : row ≠ target ∨ ¬(start + 8 ≤ byte.val ∧ byte.val < start + 16)) (a : Fin 8) :
      address base row byte ≠
        base + BitVec.ofNat 64 (target.val * stride + start) + 8 + BitVec.ofNat 64 a.val := by
    rw [← high target a]
    intro equal
    obtain ⟨same, position⟩ := address_injective fits equal
    have valEq := congrArg Fin.val position
    rcases apart with distinct | range
    · exact distinct same
    · exact range (by have := a.isLt; dsimp at valEq; omega)
  have positionLow (target : Index bits) (inRange : start ≤ byte.val ∧ byte.val < start + 8) :
      address base target byte = base + BitVec.ofNat 64 (target.val * stride + start) +
        BitVec.ofNat 64 (byte.val - start) := by
    have h : (⟨start + (byte.val - start), by omega⟩ : Fin stride) = byte :=
      Fin.ext (by dsimp; omega)
    simpa only [h] using low target ⟨byte.val - start, by omega⟩
  have positionHigh (target : Index bits) (inRange : start + 8 ≤ byte.val ∧ byte.val < start + 16) :
      address base target byte = base + BitVec.ofNat 64 (target.val * stride + start) +
        8 + BitVec.ofNat 64 (byte.val - (start + 8)) := by
    have h : (⟨start + 8 + (byte.val - (start + 8)), by omega⟩ : Fin stride) = byte :=
      Fin.ext (by dsimp; omega)
    simpa only [h] using high target ⟨byte.val - (start + 8), by omega⟩
  change (exchanged m left right).read8 _ = _
  unfold exchanged
  dsimp only [left, right]
  by_cases first : row = i
  · subst row
    rw [read8_write64_outside_ne _ _ _ _ (otherHigh j (Or.inl different)),
      read8_write64_outside_ne _ _ _ _ (otherLow j (Or.inl different))]
    by_cases upper : start + 8 ≤ byte.val ∧ byte.val < start + 16
    · rw [if_pos (by omega), if_pos rfl, positionHigh i upper, positionHigh j upper]
      rw [write64_byte _ (base + BitVec.ofNat 64 (i.val * stride + start) + 8) _ ⟨byte.val - (start + 8), by omega⟩, read64_byte]
    · rw [read8_write64_outside_ne _ _ _ _ (otherHigh i (Or.inr upper))]
      by_cases lower : start ≤ byte.val ∧ byte.val < start + 8
      · rw [if_pos (by omega), if_pos rfl, positionLow i lower, positionLow j lower]
        rw [write64_byte _ (base + BitVec.ofNat 64 (i.val * stride + start)) _ ⟨byte.val - start, by omega⟩, read64_byte]
      · rw [if_neg (by omega), read8_write64_outside_ne _ _ _ _ (otherLow i (Or.inr lower))]
  · by_cases second : row = j
    · subst row
      by_cases upper : start + 8 ≤ byte.val ∧ byte.val < start + 16
      · rw [if_pos (by omega), if_neg first, if_pos rfl, positionHigh j upper, positionHigh i upper]
        rw [write64_byte _ (base + BitVec.ofNat 64 (j.val * stride + start) + 8) _ ⟨byte.val - (start + 8), by omega⟩, read64_byte]
      · rw [read8_write64_outside_ne _ _ _ _ (otherHigh j (Or.inr upper))]
        by_cases lower : start ≤ byte.val ∧ byte.val < start + 8
        · rw [if_pos (by omega), if_neg first, if_pos rfl, positionLow j lower, positionLow i lower]
          rw [write64_byte _ (base + BitVec.ofNat 64 (j.val * stride + start)) _ ⟨byte.val - start, by omega⟩, read64_byte]
        · rw [if_neg (by omega), read8_write64_outside_ne _ _ _ _ (otherLow j (Or.inr lower)),
            read8_write64_outside_ne _ _ _ _ (otherHigh i (Or.inl first)),
            read8_write64_outside_ne _ _ _ _ (otherLow i (Or.inl first))]
    · rw [read8_write64_outside_ne _ _ _ _ (otherHigh j (Or.inl second)),
        read8_write64_outside_ne _ _ _ _ (otherLow j (Or.inl second)),
        read8_write64_outside_ne _ _ _ _ (otherHigh i (Or.inl first)),
        read8_write64_outside_ne _ _ _ _ (otherLow i (Or.inl first))]
      by_cases insideByte : start ≤ byte.val ∧ byte.val < start + 16 <;> simp [insideByte, first, second]

end Crypto.KzgBitReversal.ARM64
