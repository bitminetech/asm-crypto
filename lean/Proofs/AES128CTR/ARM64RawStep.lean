import Proofs.AES128CTR.ARM64RawRotate
import Proofs.ChaCha20.XorMemory

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (address_reconstruct read32_of_cells read32_write32 write32_cells_outside)
open Crypto.ChaCha20 (atByte atByte_add atByte_delta)

def rawWordAddress (s : Arm64.State) (i : Nat) : BitVec 64 := s.sp + BitVec.ofNat 64 (4 * i)

theorem raw_address (s : Arm64.State) (i : Nat) (index : s.readReg64 .x21 = BitVec.ofNat 64 i) :
    expansionWordAddress s = rawWordAddress s i := by
  rw [expansionWordAddress, rawWordAddress, index, BitVec.shiftLeft_eq_mul_twoPow]
  change s.sp + BitVec.ofNat 64 i * BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_mul, Nat.mul_comm i]

theorem raw_earlier (s : Arm64.State) (i k : Nat) (past : k ≤ i) :
    rawWordAddress s i - BitVec.ofNat 64 (4 * k) = rawWordAddress s (i - k) := by
  have sum : 4 * (i - k) + 4 * k = 4 * i := by omega
  conv => lhs; unfold rawWordAddress; rw [← sum, BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  rfl

private theorem offset_distance (base : BitVec 64) (a b len : Nat)
    (left : a < 512) (right : b < 512) (size : len ≤ 512)
    (apart : b + len ≤ a ∨ a < b) :
    len ≤ ((base + BitVec.ofNat 64 a) - (base + BitVec.ofNat 64 b)).toNat := by
  rw [← BitVec.sub_sub, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_sub,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]
  rcases apart with after | before
  · rw [show (2 ^ 64 - b) + a = (a - b) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega : (2 ^ 64 - b) + a < 2 ^ 64)]
    omega

theorem raw_byte_outside (s : Arm64.State) (j : Fin 44) (byte : Fin 4) :
    OutsideExpandSubWord s (rawWordAddress s j.val + BitVec.ofNat 64 byte.val) := by
  have word := j.isLt
  have lane := byte.isLt
  let offset := 4 * j.val + byte.val
  have small : offset < 176 := by dsimp [offset]; omega
  have address : rawWordAddress s j.val + BitVec.ofNat 64 byte.val = s.sp + BitVec.ofNat 64 offset := by
    simp only [rawWordAddress, BitVec.add_assoc, ← BitVec.ofNat_add, offset]
  have rebased : s.sp + BitVec.ofNat 64 offset = sboxStack s + BitVec.ofNat 64 (288 + offset) := by
    rw [sboxStack, BitVec.ofNat_add 288 offset, ← BitVec.add_assoc, show BitVec.ofNat 64 288 = 288#64 from rfl,
      BitVec.sub_add_cancel]
  refine ⟨?_, ?_, ?_⟩
  · rw [address]
    exact offset_distance s.sp offset 176 64 (by omega) (by decide) (by decide) (.inr small)
  · intro k
    rw [address]
    have slot := k.isLt
    rw [rebased]
    exact offset_distance (sboxStack s) (288 + offset) (64 * k.val) 64 (by omega) (by omega)
      (by decide) (.inl (by omega))
  · rw [address]
    rw [rebased]
    exact offset_distance (sboxStack s) (288 + offset) 256 32 (by omega) (by decide) (by decide) (.inl (by omega))

private theorem raw_words_separated (s : Arm64.State) (i j : Fin 44) (previous : j.val < i.val) (byte : Fin 4) :
    4 ≤ ((rawWordAddress s j.val + BitVec.ofNat 64 byte.val) - rawWordAddress s i.val).toNat := by
  have wi := i.isLt
  have wj := j.isLt
  have lane := byte.isLt
  simp only [rawWordAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_distance s.sp (4 * j.val + byte.val) (4 * i.val) 4 (by omega) (by omega) (by decide) (.inr (by omega))

structure RawWordAccess (s : Arm64.State) (i : Fin 44) : Prop where
  ordinary : i.val % 4 ≠ 0 →
    s.mem.canRead (expansionWordAddress s - 4#64) 4 = true ∧
    s.mem.canRead (expansionWordAddress s - 16#64) 4 = true ∧
    s.mem.canWrite (expansionWordAddress s) 4 = true
  rotates : i.val % 4 = 0 → RotatingExpansionAccess s i

def expandRawWord (s : Arm64.State) : Arm64.State :=
  if (s.readReg64 .x21).toNat % 4 = 0 then expandRotatingWord s else expandOrdinaryWord s

structure OutsideRawExpansion (s : Arm64.State) (p : BitVec 64) : Prop where
  words : 176 ≤ (p - s.sp).toNat
  subword : OutsideExpandSubWord s p

theorem OutsideRawExpansion.of_stack {s t : Arm64.State} {p : BitVec 64} (sp : s.sp = t.sp)
    (outside : OutsideRawExpansion t p) : OutsideRawExpansion s p := by
  refine ⟨?_, ⟨?_, ?_, ?_⟩⟩
  · rw [sp]; exact outside.words
  · rw [subWordBuffer, sp]; exact outside.subword.window
  · rw [sboxStack, sp]; exact outside.subword.scratch
  · rw [sboxStack, sp]; exact outside.subword.saved

private theorem outside_raw_word (s : Arm64.State) (i : Fin 44) (p : BitVec 64)
    (outside : 176 ≤ (p - s.sp).toNat) : 4 ≤ (p - rawWordAddress s i.val).toNat := by
  by_contra! near
  have index := i.isLt
  let d := (p - rawWordAddress s i.val).toNat
  have address : atByte (atByte s.sp (4 * i.val)) d = p := address_reconstruct _ _
  rw [atByte_add] at address
  change d < 4 at near
  rw [← address, atByte_delta _ _ (by omega)] at outside
  omega

attribute [local irreducible] expandRotatingWord expandOrdinaryWord

set_option maxRecDepth 8192 in
theorem expand_raw_word_effect (s : Arm64.State) (i : Fin 44) (afterKey : 4 ≤ i.val)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (access : RawWordAccess s i) :
    let out := expandRawWord s
    out.mem.read32 (rawWordAddress s i.val) = scheduleWord i.val
      (s.mem.read32 (rawWordAddress s (i.val - 1))) (s.mem.read32 (rawWordAddress s (i.val - 4)))
      (expansionConstant i.val) ∧
    (∀ j : Fin 44, j.val < i.val → out.mem.read32 (rawWordAddress s j.val) = s.mem.read32 (rawWordAddress s j.val)) ∧
    out.readReg64 .x21 = BitVec.ofNat 64 (i.val + 1) ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
    out.readReg64 .x22 = s.readReg64 .x22 + (if i.val % 4 = 0 then 1#64 else 0#64) ∧
    out.sp = s.sp ∧ out.status = s.status ∧ out.pc = (if i.val < 43 then s.pc else s.pc + 112#64) := by
  have limit := i.isLt
  have atIndex : (s.readReg64 .x21).toNat = i.val := by rw [index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have address := raw_address s i.val index
  have prev : expansionWordAddress s - 4#64 = rawWordAddress s (i.val - 1) :=
    address ▸ raw_earlier s i.val 1 (by omega)
  have back : expansionWordAddress s - 16#64 = rawWordAddress s (i.val - 4) :=
    address ▸ raw_earlier s i.val 4 afterKey
  simp only [expandRawWord, atIndex]
  by_cases rotates : i.val % 4 = 0
  · obtain ⟨value, next, schedule, constant, sp, status, pc, frame⟩ :=
      rotating_expansion_word_effect s i index rotates (access.rotates rotates)
    have more : i.val < 43 := by omega
    simp only [if_pos rotates, if_pos more]
    rw [prev, back, address] at value
    refine ⟨value, ?_, next, schedule, constant, sp, status, pc⟩
    intro j earlier
    apply read32_of_cells
    intro byte
    exact frame _ (raw_byte_outside s j byte) (address ▸ raw_words_separated s i j earlier byte)
  · obtain ⟨previous, fourth, write⟩ := access.ordinary rotates
    obtain ⟨mem, next, schedule, constant, sp, status, pc⟩ :=
      ordinary_expansion_word_effect s i index rotates previous fourth write
    simp only [if_neg rotates, BitVec.add_zero]
    rw [prev, back, address] at mem
    refine ⟨?_, ?_, next, schedule, constant, sp, status, pc⟩
    · rw [mem, read32_write32]
      simp only [scheduleWord, if_neg rotates]
    · intro j earlier
      apply read32_of_cells
      intro byte
      rw [mem]
      exact write32_cells_outside _ _ _ _ (raw_words_separated s i j earlier byte)

theorem expand_raw_word_cells (s : Arm64.State) (i : Fin 44)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (access : RawWordAccess s i)
    (p : BitVec 64) (outside : OutsideRawExpansion s p) :
    (expandRawWord s).mem.cells p = s.mem.cells p := by
  have bound := i.isLt
  have atIndex : (s.readReg64 .x21).toNat = i.val := by rw [index, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have apart : 4 ≤ (p - expansionWordAddress s).toNat := by
    rw [raw_address s i.val index]
    exact outside_raw_word s i p outside.words
  unfold expandRawWord
  rw [atIndex]
  by_cases rotate : i.val % 4 = 0
  · rw [if_pos rotate]
    exact (rotating_expansion_word_effect s i index rotate (access.rotates rotate)).2.2.2.2.2.2.2 p outside.subword apart
  · rw [if_neg rotate]
    obtain ⟨prev, back, write⟩ := access.ordinary rotate
    rw [(ordinary_expansion_word_effect s i index rotate prev back write).1]
    exact write32_cells_outside _ _ _ _ apart

end Crypto.AES128CTR.ARM64
