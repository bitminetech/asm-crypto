import Proofs.AES128CTR.RISCV64SubWord
import Proofs.ARM64.ImportedCellFrame

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.ARM64.Imported (read8_of_cell read32_of_cells)

def rawWordAddress (s : CPU) (i : Nat) : BitVec 64 := s.reg 2#5 + BitVec.ofNat 64 (4 * i)
def rawWord (s : CPU) (i : Nat) : BitVec 32 := s.mem.read32 (rawWordAddress s i)

def prepareExpandWord (s : CPU) (n : Fin 40) : CPU :=
  let loaded := runDecoded expandLoadPrevious s
  if n.val % 4 = 0 then runDecoded expandRcon (rotateSubWord loaded) else loaded

structure ExpandWordAccess (s : CPU) (n : Fin 40) : Prop where
  transform : n.val % 4 = 0 → SubWordAccess (subWordPrepare (runDecoded expandLoadPrevious s))
  rconOutside : n.val % 4 = 0 → OutsideSubWord s (s.reg 20#5)

private theorem raw_offsets (n : Fin 40) :
    (BitVec.ofNat 64 (n.val + 4) <<< 2) - 4#64 = BitVec.ofNat 64 (4 * (n.val + 3)) ∧
    (BitVec.ofNat 64 (n.val + 4) <<< 2) - 16#64 = BitVec.ofNat 64 (4 * n.val) ∧
    (BitVec.ofNat 64 (n.val + 4) <<< 2) = BitVec.ofNat 64 (4 * (n.val + 4)) := by
  fin_cases n <;> decide +kernel

theorem expand_word_addresses (s : CPU) (n : Fin 40) (index : s.reg 19#5 = BitVec.ofNat 64 (n.val + 4)) :
    expandWordAddress s - 4#64 = rawWordAddress s (n.val + 3) ∧
    expandWordAddress s - 16#64 = rawWordAddress s n.val ∧
    expandWordAddress s = rawWordAddress s (n.val + 4) := by
  obtain ⟨previous, back, next⟩ := raw_offsets n
  simp only [expandWordAddress, rawWordAddress, index, BitVec.sub_eq_add_neg, BitVec.add_assoc] at previous back ⊢
  rw [previous, back, next]
  exact ⟨rfl, rfl, rfl⟩

theorem raw_read_stable (s out : CPU) (i : Nat) (stack : out.reg 2#5 = s.reg 2#5)
    (preserved : ∀ j : Fin 4, out.mem.cells (rawWordAddress s i + BitVec.ofNat 64 j.val) =
      s.mem.cells (rawWordAddress s i + BitVec.ofNat 64 j.val)) : rawWord out i = rawWord s i := by
  unfold rawWord rawWordAddress
  rw [stack]
  exact read32_of_cells _ preserved

structure ExpandWordPreparation (s out : CPU) (n : Fin 40) : Prop where
  value : (out.reg 21#5).setWidth 32 =
    if n.val % 4 = 0 then subWord32 ((rawWord s (n.val + 3)).rotateRight 8) ^^^ (s.mem.read8 (s.reg 20#5)).zeroExtend 32
    else rawWord s (n.val + 3)
  stack : out.reg 2#5 = s.reg 2#5
  index : out.reg 19#5 = s.reg 19#5
  schedule : out.reg 18#5 = s.reg 18#5
  roundConstant : out.reg 20#5 = s.reg 20#5 + (if n.val % 4 = 0 then 1#64 else 0#64)
  frame : ∀ p, OutsideSubWord s p → out.mem.cells p = s.mem.cells p

attribute [local irreducible] runDecoded rotateSubWord

set_option maxRecDepth 8192 in
theorem prepare_expand_word_effect (base : BitVec 64) (s : CPU) (n : Fin 40)
    (pc : s.pc = expandPC base 0x36) (index : s.reg 19#5 = BitVec.ofNat 64 (n.val + 4))
    (aligned : base.toNat % 2 = 0) (access : ExpandWordAccess s n) :
    ExpandWordPreparation s (prepareExpandWord s n) n ∧ (prepareExpandWord s n).pc = expandPC base 0x90 := by
  have start := expand_load_previous_effect base s n pc index
  have calls := access.transform
  unfold prepareExpandWord
  dsimp only at start ⊢
  generalize shape : runDecoded expandLoadPrevious s = loaded at start calls ⊢
  obtain ⟨word, memory, kept, position⟩ := start
  have previous : loaded.reg 21#5 = (rawWord s (n.val + 3)).zeroExtend 64 := by
    rw [word, (expand_word_addresses s n index).1]
    rfl
  have saved (r : Reg) (h : expansionKeeps r) : loaded.reg r = s.reg r := by
    rcases h with rfl | rfl | rfl | rfl <;> exact kept _ (by decide) (by decide) (by decide)
  have stack := kept 2#5 (by decide) (by decide) (by decide)
  by_cases rotates : n.val % 4 = 0
  · rw [if_pos rotates]
    have cursor : loaded.pc = expandPC base 0x48 := by rw [position, if_pos rotates]
    have substituted := rotate_subword_effect base loaded (rawWord s (n.val + 3)) previous cursor aligned (calls rotates)
    dsimp only at substituted
    generalize shape₂ : rotateSubWord loaded = rotated at substituted ⊢
    obtain ⟨subword, sp, next, preserved, frame⟩ := substituted
    obtain ⟨value, advance, unchanged, after, registers⟩ := expand_rcon_effect rotated
    have sameSP : rotated.reg 2#5 = s.reg 2#5 := sp.trans stack
    have const : rotated.reg 20#5 = s.reg 20#5 :=
      (preserved _ (Or.inr (Or.inr (Or.inr rfl)))).trans (saved _ (Or.inr (Or.inr (Or.inr rfl))))
    have safe (p : BitVec 64) (away : OutsideSubWord s p) : OutsideSubWord loaded p := by
      have buffer : subWordBuffer loaded = subWordBuffer s := congrArg (· + 176#64) stack
      exact ⟨by rw [buffer]; exact away.buffer, by rw [stack]; exact away.stack⟩
    have constant : rotated.mem.read8 (rotated.reg 20#5) = s.mem.read8 (s.reg 20#5) := by
      rw [const]
      apply read8_of_cell
      exact (frame _ (safe _ (access.rconOutside rotates))).trans (congrArg (fun m : Arm64.Memory => m.cells _) memory)
    refine ⟨⟨?_, (registers _ (by decide) (by decide) (by decide)).trans sameSP,
      (registers _ (by decide) (by decide) (by decide)).trans ((preserved _ (Or.inr (Or.inr (Or.inl rfl)))).trans (saved _ (Or.inr (Or.inr (Or.inl rfl))))),
      (registers _ (by decide) (by decide) (by decide)).trans ((preserved _ (Or.inr (Or.inl rfl))).trans (saved _ (Or.inr (Or.inl rfl)))),
      ?_, ?_⟩, ?_⟩
    · have address : rotated.reg 2#5 + 176#64 = subWordBuffer loaded := congrArg (· + 176#64) sp
      rw [value, address, subword, constant, if_pos rotates]
      simp [BitVec.setWidth_xor, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
    · rw [advance, const, if_pos rotates]
    · intro p away
      rw [unchanged]
      exact (frame p (safe p away)).trans (congrArg (fun m : Arm64.Memory => m.cells p) memory)
    · rw [after, next]
      exact expand_pc_plus base 0x82 14
  · rw [if_neg rotates]
    refine ⟨⟨?_, stack, saved _ (Or.inr (Or.inr (Or.inl rfl))), saved _ (Or.inr (Or.inl rfl)), ?_, ?_⟩, ?_⟩
    · rw [previous, if_neg rotates]
      simp [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
    · rw [saved _ (Or.inr (Or.inr (Or.inr rfl))), if_neg rotates, BitVec.add_zero]
    · intro p _
      exact congrArg (fun m : Arm64.Memory => m.cells p) memory
    · rw [position, if_neg rotates]

end Crypto.AES128CTR.RISCV64
