import Proofs.Ed25519Hash.ARM64Wrapper
import Proofs.Ed25519Hash.PrefixMemory

namespace Crypto.Ed25519.Hash.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_canRead writeWords_canWrite)

def copyPrefix (s : State) : Nat → State
  | 0 => s
  | n + 1 => runDecoded copyBody (copyPrefix s n)

private def src (s : State) := s.readReg64 .x0
private def dst (s : State) := s.readReg64 .x11
private def inputWord (s : State) (i : Nat) := s.mem.read64 (src s + BitVec.ofNat 64 (8 * i))

structure PrefixPlacement (s : State) (words : Nat) : Prop where
  length : words = 4 ∨ words = 8
  count : s.readReg64 .x2 = BitVec.ofNat 64 (8 * words)
  sourceValid : (⟨src s, 8 * words⟩ : Region).Valid
  destinationValid : (⟨dst s, 8 * words⟩ : Region).Valid
  disjoint : (⟨dst s, 8 * words⟩ : Region).Disjoint ⟨src s, 8 * words⟩
  readable : ∀ i < words, s.mem.canRead (src s + BitVec.ofNat 64 (8 * i)) 8 = true
  writable : ∀ i < words, s.mem.canWrite (dst s + BitVec.ofNat 64 (8 * i)) 8 = true

structure PrefixView (s out : State) (count words : Nat) : Prop where
  memory : out.mem = writeWords s.mem (dst s) (inputWord s) count
  countReg : out.readReg64 .x2 = BitVec.ofNat 64 (8 * (words - count))
  sourceReg : src out = src s + BitVec.ofNat 64 (8 * count)
  destReg : dst out = dst s + BitVec.ofNat 64 (8 * count)
  stack : out.sp = s.sp
  status : out.status = s.status
  message : out.readReg64 .x20 = s.readReg64 .x20
  output : out.readReg64 .x19 = s.readReg64 .x19
  pc : out.pc = if count < words then s.pc else s.pc + 16#64

theorem prefix_effect (s : State) (words : Nat) (ready : PrefixPlacement s words)
    (n : Nat) (limit : n ≤ words) : PrefixView s (copyPrefix s n) n words := by
  have wordsPos : 0 < words := by rcases ready.length with rfl | rfl <;> decide
  have wordsFit : 8 * words < 2^64 := by rcases ready.length with rfl | rfl <;> decide
  induction n with
  | zero =>
    refine ⟨rfl, ready.count, ?_, ?_, rfl, rfl, rfl, rfl, ?_⟩
    · simp [copyPrefix]
    · simp [copyPrefix]
    · simp [copyPrefix, wordsPos]
  | succ n ih =>
    let mid := copyPrefix s n
    have fit : n < words := by omega
    have prev := ih (Nat.le_of_lt fit)
    have grants : WordGrants mid := by
      constructor
      · change mid.mem.canRead (src mid) 8 = true
        rw [prev.memory, prev.sourceReg]
        exact writeWords_canRead _ _ _ _ _ _ (ready.readable n fit)
      · change mid.mem.canWrite (dst mid) 8 = true
        rw [prev.memory, prev.destReg, writeWords_canWrite]
        exact ready.writable n fit
    have step := copyWord_effect mid grants
    change PrefixView s (runDecoded copyBody mid) (n + 1) words
    refine ⟨?_, ?_, ?_, ?_, step.stack.trans prev.stack, step.status.trans prev.status,
      step.message.trans prev.message, step.output.trans prev.output, ?_⟩
    · rw [step.memory, show mid.readReg64 .x11 = dst mid from rfl, show mid.readReg64 .x0 = src mid from rfl,
        prev.memory, prev.sourceReg, prev.destReg, copy_preserves_input_word _ _ _ _ words n fit
          ready.sourceValid ready.destinationValid ready.disjoint]
      rfl
    · rw [step.count, prev.countReg, remaining_bytes fit]
    · change (runDecoded copyBody mid).readReg64 .x0 = _
      rw [step.source, show mid.readReg64 .x0 = src mid from rfl, prev.sourceReg, BitVec.add_assoc, next_word]
    · change (runDecoded copyBody mid).readReg64 .x11 = _
      rw [step.dest, show mid.readReg64 .x11 = dst mid from rfl, prev.destReg, BitVec.add_assoc, next_word]
    · rw [step.pc, prev.pc, if_pos fit, prev.countReg]
      simp only [last_word fit wordsFit]
      by_cases last : n + 1 = words
      · simp only [last, if_true, Nat.lt_irrefl, if_false]
      · rw [if_neg last, if_pos (by omega : n + 1 < words)]

theorem copied_prefix_word (s : State) (words : Nat) (ready : PrefixPlacement s words) (i : Fin words) :
    (copyPrefix s words).mem.read64 (dst s + BitVec.ofNat 64 (8 * i.val)) = inputWord s i.val := by
  have fit : 8 * words < 2^64 := by rcases ready.length with rfl | rfl <;> decide
  rw [(prefix_effect s words ready words (by rfl)).memory]
  exact writeWords_word _ _ _ words i.val i.isLt fit

end Crypto.Ed25519.Hash.ARM64
