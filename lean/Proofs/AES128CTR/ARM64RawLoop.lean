import Proofs.AES128CTR.ARM64RawStep
import Proofs.AES128CTR.ExpansionPrefix

namespace Crypto.AES128CTR.ARM64

open Crypto.Reference (AES128Key)

def runRawExpansion (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => expandRawWord (runRawExpansion s n)

def RawExpansionAccess (s : Arm64.State) (n : Nat) : Prop :=
  ∀ i : Fin 44, 4 ≤ i.val → i.val < 4 + n → RawWordAccess (runRawExpansion s (i.val - 4)) i

attribute [local irreducible] expandRawWord

set_option maxRecDepth 8192 in
theorem raw_expansion_effect (s : Arm64.State) (key : AES128Key) (n : Nat) (limit : n ≤ 40)
    (index : s.readReg64 .x21 = 4#64)
    (initial : ∀ i : Fin 44, i.val < 4 → s.mem.read32 (rawWordAddress s i.val) = (initialWords key).getD i.val 0)
    (access : RawExpansionAccess s n) :
    let out := runRawExpansion s n
    (∀ i : Fin 44, i.val < 4 + n → out.mem.read32 (rawWordAddress s i.val) = (expandWordsPrefix key n).getD i.val 0) ∧
    out.readReg64 .x21 = BitVec.ofNat 64 (4 + n) ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
    out.readReg64 .x22 = s.readReg64 .x22 + BitVec.ofNat 64 ((n + 3) / 4) ∧
    out.sp = s.sp ∧ out.status = s.status ∧ out.pc = (if n = 40 then s.pc + 112#64 else s.pc) := by
  induction n with
  | zero =>
    refine ⟨initial, index, rfl, ?_, rfl, rfl, rfl⟩
    change s.readReg64 .x22 = s.readReg64 .x22 + 0#64
    rw [BitVec.add_zero]
  | succ n ih =>
    let i : Fin 44 := ⟨4 + n, by omega⟩
    let prior := runRawExpansion s n
    let out := expandRawWord prior
    obtain ⟨words, atIndex, schedule, constant, sp, live, pc⟩ := ih (by omega)
      (fun j first before => access j first (by omega))
    have permission : RawWordAccess prior i := by
      have step := access i (by change 4 ≤ 4 + n; omega) (by change 4 + n < 4 + (n + 1); omega)
      change RawWordAccess (runRawExpansion s (4 + n - 4)) i at step
      rw [show 4 + n - 4 = n by omega] at step
      exact step
    obtain ⟨value, kept, next, base, round, nextSP, status, branch⟩ :=
      expand_raw_word_effect prior i (by change 4 ≤ 4 + n; omega) atIndex permission
    have address (j : Nat) : rawWordAddress prior j = rawWordAddress s j := by unfold rawWordAddress; rw [sp]
    have prev := words (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin 44) (by change 4 + n - 1 < 4 + n; omega)
    have back := words (⟨i.val - 4, by have := i.isLt; omega⟩ : Fin 44) (by change 4 + n - 4 < 4 + n; omega)
    refine ⟨?_, ?_, base.trans schedule, ?_, nextSP.trans sp, status.trans live, ?_⟩
    · intro j earlier
      change out.mem.read32 (rawWordAddress s j.val) = _
      by_cases current : j = i
      · subst j
        rw [← address, value, address, address, prev, back, expandWordsPrefix_last]
        rfl
      · have unequal : j.val ≠ 4 + n := fun same => current (Fin.ext same)
        have previous : j.val < 4 + n := by omega
        rw [← address, kept j (by exact previous), address, words j previous,
          expandWordsPrefix_previous key n j.val previous]
    · exact next
    · change out.readReg64 .x22 = _
      rw [round, constant, BitVec.add_assoc]
      have advance (step : Nat) (count : (n + 3) / 4 + step = (n + 1 + 3) / 4) :
          BitVec.ofNat 64 ((n + 3) / 4) + BitVec.ofNat 64 step = BitVec.ofNat 64 ((n + 1 + 3) / 4) := by
        rw [← BitVec.ofNat_add, count]
      change s.readReg64 .x22 + (BitVec.ofNat 64 ((n + 3) / 4) + _) = _
      by_cases rotates : (4 + n) % 4 = 0
      · rw [if_pos rotates, advance 1 (by omega)]
      · rw [if_neg rotates, advance 0 (by omega)]
    · change out.pc = _
      rw [branch, pc, if_neg (by omega : n ≠ 40)]
      by_cases last : n + 1 = 40
      · have stop : ¬i.val < 43 := by change ¬4 + n < 43; omega
        rw [if_neg stop, if_pos last]
      · have more : i.val < 43 := by change 4 + n < 43; omega
        rw [if_pos more, if_neg last]

theorem raw_expansion_words (s : Arm64.State) (key : AES128Key) (index : s.readReg64 .x21 = 4#64)
    (initial : ∀ i : Fin 44, i.val < 4 → s.mem.read32 (rawWordAddress s i.val) = (initialWords key).getD i.val 0)
    (access : RawExpansionAccess s 40) (i : Fin 44) :
    (runRawExpansion s 40).mem.read32 (rawWordAddress (runRawExpansion s 40) i.val) = (expandWords key).getD i.val 0 := by
  obtain ⟨words, _, _, _, sp, _, _⟩ := raw_expansion_effect s key 40 (by decide) index initial access
  have address : rawWordAddress (runRawExpansion s 40) i.val = rawWordAddress s i.val := by unfold rawWordAddress; rw [sp]
  rw [address]
  exact words i i.isLt

theorem raw_expansion_cells (s : Arm64.State) (key : AES128Key) (n : Nat) (limit : n ≤ 40)
    (index : s.readReg64 .x21 = 4#64)
    (initial : ∀ i : Fin 44, i.val < 4 → s.mem.read32 (rawWordAddress s i.val) = (initialWords key).getD i.val 0)
    (access : RawExpansionAccess s n) (p : BitVec 64) (outside : OutsideRawExpansion s p) :
    (runRawExpansion s n).mem.cells p = s.mem.cells p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let i : Fin 44 := ⟨4 + n, by omega⟩
    let prior := runRawExpansion s n
    have early : RawExpansionAccess s n := fun j first before => access j first (by omega)
    have needed : RawWordAccess prior i := by
      have step := access i (by change 4 ≤ 4 + n; omega) (by change 4 + n < 4 + (n + 1); omega)
      change RawWordAccess (runRawExpansion s (4 + n - 4)) i at step
      rw [show 4 + n - 4 = n by omega] at step
      exact step
    obtain ⟨_, cursor, _, _, stack, _, _⟩ := raw_expansion_effect s key n (by omega) index initial early
    have frame := expand_raw_word_cells prior i cursor needed p (outside.of_stack stack)
    exact frame.trans (ih (by omega) early)

end Crypto.AES128CTR.ARM64
