import Proofs.Ed25519Hash.RISCV64Wrapper
import Proofs.Ed25519Hash.PrefixMemory

namespace Crypto.Ed25519.Hash.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

def copyPrefix (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => execute copyBody (copyPrefix s n)

private def src (s : CPU) := s.reg 10#5
private def dst (s : CPU) := s.reg 11#5
private def inputWord (s : CPU) (i : Nat) := s.mem.read64 (src s + BitVec.ofNat 64 (8 * i))

structure PrefixPlacement (s : CPU) (words : Nat) : Prop where
  length : words = 4 ∨ words = 8
  count : s.reg 12#5 = BitVec.ofNat 64 (8 * words)
  sourceValid : (⟨src s, 8 * words⟩ : Region).Valid
  destinationValid : (⟨dst s, 8 * words⟩ : Region).Valid
  disjoint : (⟨dst s, 8 * words⟩ : Region).Disjoint ⟨src s, 8 * words⟩

structure PrefixView (s out : CPU) (count words : Nat) : Prop where
  memory : out.mem = writeWords s.mem (dst s) (inputWord s) count
  countReg : out.reg 12#5 = BitVec.ofNat 64 (8 * (words - count))
  sourceReg : src out = src s + BitVec.ofNat 64 (8 * count)
  destReg : dst out = dst s + BitVec.ofNat 64 (8 * count)
  stack : out.reg 2#5 = s.reg 2#5
  message : out.reg 9#5 = s.reg 9#5
  output : out.reg 8#5 = s.reg 8#5
  pc : out.pc = if count < words then s.pc else s.pc + 16#64

theorem prefix_effect (s : CPU) (words : Nat) (ready : PrefixPlacement s words)
    (n : Nat) (limit : n ≤ words) : PrefixView s (copyPrefix s n) n words := by
  have wordsPos : 0 < words := by rcases ready.length with rfl | rfl <;> decide
  have wordsFit : 8 * words < 2^64 := by rcases ready.length with rfl | rfl <;> decide
  induction n with
  | zero =>
    refine ⟨rfl, ready.count, ?_, ?_, rfl, rfl, rfl, ?_⟩
    · simp [copyPrefix]
    · simp [copyPrefix]
    · simp [copyPrefix, wordsPos]
  | succ n ih =>
    let mid := copyPrefix s n
    have fit : n < words := by omega
    have prev := ih (Nat.le_of_lt fit)
    obtain ⟨pc, stack, source, dest, count, output, message, mem⟩ := copyWord_effect mid
    change PrefixView s (execute copyBody mid) (n + 1) words
    refine ⟨?_, ?_, ?_, ?_, stack.trans prev.stack, message.trans prev.message, output.trans prev.output, ?_⟩
    · rw [mem, show mid.reg 11#5 = dst mid from rfl, show mid.reg 10#5 = src mid from rfl,
        prev.memory, prev.sourceReg, prev.destReg, copy_preserves_input_word _ _ _ _ words n fit
          ready.sourceValid ready.destinationValid ready.disjoint]
      rfl
    · rw [count, prev.countReg, remaining_bytes fit]
    · change (execute copyBody mid).reg 10#5 = _
      rw [source, show mid.reg 10#5 = src mid from rfl, prev.sourceReg, BitVec.add_assoc, next_word]
    · change (execute copyBody mid).reg 11#5 = _
      rw [dest, show mid.reg 11#5 = dst mid from rfl, prev.destReg, BitVec.add_assoc, next_word]
    · rw [pc, prev.pc, if_pos fit, prev.countReg]
      simp only [last_word fit wordsFit]
      by_cases last : n + 1 = words
      · simp only [last, if_true, Nat.lt_irrefl, if_false]
      · rw [if_neg last, if_pos (by omega : n + 1 < words)]

theorem copied_prefix_word (s : CPU) (words : Nat) (ready : PrefixPlacement s words) (i : Fin words) :
    (copyPrefix s words).mem.read64 (dst s + BitVec.ofNat 64 (8 * i.val)) = inputWord s i.val := by
  have fit : 8 * words < 2^64 := by rcases ready.length with rfl | rfl <;> decide
  rw [(prefix_effect s words ready words (by rfl)).memory]
  exact writeWords_word _ _ _ words i.val i.isLt fit

end Crypto.Ed25519.Hash.RISCV64
