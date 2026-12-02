import Proofs.AES128CTR.X86SubWordExecution
import Proofs.AES128CTR.X86ExpandRcon

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def rawWordAddress (s : Cpu) (i : Nat) : Val := s.regs.get .rsp + BitVec.ofNat 64 (4 * i)
def rawWord (s : Cpu) (i : Nat) : BitVec 32 := (s.mem.readSize .d (rawWordAddress s i)).setWidth 32

def rotateExpansionWord (n : Fin 40) : Prop := n.val % 4 = 0

instance (n : Fin 40) : Decidable (rotateExpansionWord n) :=
  inferInstanceAs (Decidable (n.val % 4 = 0))

def prepareExpandWord (s : Cpu) (n : Fin 40) : Cpu :=
  let loaded := expandReadAndTest s
  if rotateExpansionWord n then execute applyRoundConstantCode (executeRotateSubWord loaded) else loaded

structure ExpandWordAccess (base : Val) (s : Cpu) (n : Fin 40) : Prop where
  skip : canonical (expandPC base 0xf3) = true
  loop : canonical (expandPC base 0x34) = true
  transform : rotateExpansionWord n → SubWordAccess base (rotateSubWordEntry (expandReadAndTest s))
  rconOutside : rotateExpansionWord n → OutsideSubWord s (s.regs.get .r13)

private theorem raw_offsets (n : Fin 40) :
    BitVec.ofNat 64 (n.val + 4) * 4#64 + (-4#64) = BitVec.ofNat 64 (4 * (n.val + 3)) ∧
    BitVec.ofNat 64 (n.val + 4) * 4#64 + (-16#64) = BitVec.ofNat 64 (4 * n.val) ∧
    BitVec.ofNat 64 (n.val + 4) * 4#64 = BitVec.ofNat 64 (4 * (n.val + 4)) := by
  fin_cases n <;> decide +kernel

theorem expand_word_addresses (s : Cpu) (n : Fin 40) (index : s.regs.get .r12 = BitVec.ofNat 64 (n.val + 4)) :
    expandWordAddress s (-4#64) = rawWordAddress s (n.val + 3) ∧
    expandWordAddress s (-16#64) = rawWordAddress s n.val ∧
    expandWordAddress s 0#64 = rawWordAddress s (n.val + 4) := by
  obtain ⟨previous, back, next⟩ := raw_offsets n
  simp only [expandWordAddress, rawWordAddress, index, BitVec.add_assoc, previous, back]
  simp only [BitVec.add_zero, next, true_and]

theorem raw_read_stable (s t : Cpu) (i : Nat) (stack : t.regs.get .rsp = s.regs.get .rsp)
    (preserved : ∀ j : Fin 4, t.mem.read (rawWordAddress s i + BitVec.ofNat 64 j.val) =
      s.mem.read (rawWordAddress s i + BitVec.ofNat 64 j.val)) : rawWord t i = rawWord s i := by
  unfold rawWord rawWordAddress
  rw [stack]
  apply congrArg (fun value : Val => value.setWidth 32)
  apply Mem.readN_congr _ _ _ 4
  intro j width
  exact preserved ⟨j, width⟩

structure ExpandWordPreparation (s out : Cpu) (n : Fin 40) : Prop where
  value : (out.regs.get .r14).setWidth 32 =
    if rotateExpansionWord n then subWord32 ((rawWord s (n.val + 3)).rotateRight 8) ^^^ (s.mem.read (s.regs.get .r13)).setWidth 32
      else rawWord s (n.val + 3)
  live : out.ms = none
  stack : out.regs.get .rsp = s.regs.get .rsp
  index : out.regs.get .r12 = s.regs.get .r12
  schedule : out.regs.get .rbp = s.regs.get .rbp
  roundConstant : out.regs.get .r13 = s.regs.get .r13 + (if rotateExpansionWord n then 1#64 else 0#64)
  frame : ∀ p, OutsideSubWord s p → out.mem.read p = s.mem.read p

attribute [local irreducible] expandReadAndTest executeRotateSubWord execute

set_option maxRecDepth 8192 in
theorem prepare_expand_word_effect (base : Val) (s : Cpu) (n : Fin 40) (live : s.ms = none)
    (pc : s.rip = expandPC base 0x34) (index : s.regs.get .r12 = BitVec.ofNat 64 (n.val + 4))
    (access : ExpandWordAccess base s n) :
    ExpandWordPreparation s (prepareExpandWord s n) n ∧ (prepareExpandWord s n).rip = expandPC base 0xf3 := by
  have start := expand_read_and_test_effect base s n live pc index access.skip
  have rotateAccess := access.transform
  unfold prepareExpandWord
  dsimp only at start ⊢
  generalize shape : expandReadAndTest s = loaded at start rotateAccess ⊢
  obtain ⟨previous, registers, memory, running, next⟩ := start
  have oldWord : (loaded.regs.get .r14).setWidth 32 = rawWord s (n.val + 3) := by
    rw [show loaded.regs.get .r14 = _ from previous, trunc_d_setWidth,
      BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq, (expand_word_addresses s n index).1]
    rfl
  have oldSP : loaded.regs.get .rsp = s.regs.get .rsp := registers .rsp (by decide)
  have safe (p : Val) (away : OutsideSubWord s p) : OutsideSubWord loaded p := by
    have buffer : subWordBuffer loaded = subWordBuffer s := congrArg (· + 176#64) oldSP
    exact ⟨by rw [buffer]; exact away.buffer, by rw [oldSP]; exact away.stack⟩
  by_cases rotates : rotateExpansionWord n
  · have rotates' : n.val % 4 = 0 := rotates
    rw [if_pos rotates]
    have atRotate : loaded.rip = expandPC base 0x46 := by rw [show loaded.rip = _ from next, if_pos rotates']
    have sub := rotate_subword_effect base loaded running atRotate (rotateAccess rotates)
    dsimp only at sub
    generalize shape : executeRotateSubWord loaded = substituted at sub ⊢
    obtain ⟨word, sp, keep, cursor, ready, frame⟩ := sub
    obtain ⟨output, increment, saved, unchanged, rip, active⟩ := apply_round_constant_effect substituted ready
    have count : substituted.regs.get .r13 = s.regs.get .r13 :=
      (keep .r13 (Or.inr (Or.inr (Or.inr rfl)))).trans (registers .r13 (by decide))
    have const : substituted.mem.read (substituted.regs.get .r13) = s.mem.read (s.regs.get .r13) := by
      rw [count]
      exact (frame _ (safe _ (access.rconOutside rotates))).trans (congrArg (fun m : Mem => m.read _) memory)
    have pointer : subWordBuffer substituted = subWordBuffer loaded := congrArg (· + 176#64) sp
    refine ⟨⟨?_, active, (saved _ (by decide) (by decide) (by decide)).trans (sp.trans oldSP),
      (saved _ (by decide) (by decide) (by decide)).trans ((keep .r12 (Or.inr (Or.inr (Or.inl rfl)))).trans (registers _ (by decide))),
      (saved _ (by decide) (by decide) (by decide)).trans ((keep .rbp (Or.inr (Or.inl rfl))).trans (registers _ (by decide))),
      ?_, ?_⟩, ?_⟩
    · rw [output, pointer, word, oldWord, const, if_pos rotates]
    · rw [increment, count, if_pos rotates]
    · intro p away
      rw [unchanged]
      exact (frame p (safe p away)).trans (congrArg (fun m : Mem => m.read p) memory)
    · rw [rip, cursor, expandPC, expandPC, BitVec.add_assoc]
      rfl
  · have rotates' : ¬n.val % 4 = 0 := rotates
    rw [if_neg rotates]
    refine ⟨⟨?_, running, oldSP, registers _ (by decide), registers _ (by decide), ?_, ?_⟩, ?_⟩
    · rwa [if_neg rotates]
    · rw [registers .r13 (by decide), if_neg rotates, BitVec.add_zero]
    · intro p _
      exact congrArg (fun m : Mem => m.read p) memory
    · rw [show loaded.rip = _ from next, if_neg rotates']

end Crypto.AES128CTR.X86_64
