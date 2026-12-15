import Proofs.BlsAggregateKeys.ARMRound
import Proofs.BlsFp12Conjugate.CopyMemory
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsAggregateKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted addImm run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word)

def copied (s : State) : Nat → State
  | 0 => s
  | n + 1 => runDecoded repeatPair (copied s n)

structure Copied (s out : State) (n : Nat) : Prop where
  memory : out.mem = copyWords s.mem (pairTarget s) (pairSource s) (2 * n)
  pc : out.pc = (if n = 9 then s.pc + 16#64 else s.pc)
  source : pairSource out = pairSource s + BitVec.ofNat 64 (16 * n)
  target : pairTarget out = pairTarget s + BitVec.ofNat 64 (16 * n)
  live : out.status = s.status
  stack : out.sp = s.sp
  output : out.readReg64 .x20 = s.readReg64 .x20
  key : out.readReg64 .x21 = s.readReg64 .x21
  count : out.readReg64 .x22 = s.readReg64 .x22
  pairs : out.readReg64 .x11 = BitVec.ofNat 64 (9 - n)

private theorem counter (n : Fin 9) :
    (BitVec.ofNat 64 (9 - n.val) = 1#64 ↔ n.val + 1 = 9) ∧
    BitVec.ofNat 64 (9 - n.val) - 1#64 = BitVec.ofNat 64 (9 - (n.val + 1)) := by
  revert n; decide +kernel

set_option maxRecDepth 10000 in
theorem copy_prefix (s : Arm64.State) (pairs : s.readReg64 .x11 = 9#64)
    (d : (copiedRegion (pairTarget s) (2 * 9)).Valid) (r : (copiedRegion (pairSource s) (2 * 9)).Valid)
    (shares : pairTarget s = pairSource s ∨
      (copiedRegion (pairTarget s) (2 * 9)).Disjoint (copiedRegion (pairSource s) (2 * 9)))
    (readable : ∀ i : Fin (2 * 9), s.mem.canRead (pairSource s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writable : ∀ i : Fin (2 * 9), s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (fits : n ≤ 9) :
    Copied s (copied s n) n := by
  induction n with
  | zero => exact ⟨rfl, rfl, by simp [copied], by simp [copied], rfl, rfl, rfl, rfl, rfl, pairs⟩
  | succ n ih =>
    let mid := copied s n
    have old := ih (by omega)
    have lo : 8 * (2 * n) = 16 * n := by omega
    have hi : 8 * (2 * n + 1) = 16 * n + 8 := by omega
    have fitLow : 2 * n < 2 * 9 := by omega
    have fitHigh : 2 * n + 1 < 2 * 9 := by omega
    have rl : mid.mem.canRead (pairSource mid) 8 = true := by
      rw [old.memory, old.source, ← lo]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2 * n, fitLow⟩)
    have rh : mid.mem.canRead (pairSource mid + 8#64) 8 = true := by
      rw [old.memory, old.source, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi]
      exact writeWords_canRead _ _ _ _ _ _ (readable ⟨2 * n + 1, fitHigh⟩)
    have wl : mid.mem.canWrite (pairTarget mid) 8 = true := by
      rw [old.memory, old.target, ← lo, copyWords, writeWords_canWrite]
      exact writable ⟨2 * n, fitLow⟩
    have wh : mid.mem.canWrite (pairTarget mid + 8#64) 8 = true := by
      rw [old.memory, old.target, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi, copyWords, writeWords_canWrite]
      exact writable ⟨2 * n + 1, fitHigh⟩
    obtain ⟨memory, src, dst, pc, live, stack, out, key, count, rem⟩ := pair_step mid rl rh wl wh
    have idx := counter ⟨n,by omega⟩
    refine ⟨?_, ?_, ?_, ?_, live.trans old.live, stack.trans old.stack,
      out.trans old.output, key.trans old.key, count.trans old.count, ?_⟩
    · rw [copied,memory, old.memory, old.source, old.target, ← lo]
      have low := source_word s.mem (pairTarget s) (pairSource s) (2 * n) (2 * n) (2 * 9) d r shares
        (Nat.le_refl _) fitLow
      have high := source_word s.mem (pairTarget s) (pairSource s) (2 * n) (2 * n + 1) (2 * 9) d r shares
        (by omega) fitHigh
      rw [← lo] at hi
      rw [hi, BitVec.ofNat_add, ← BitVec.add_assoc] at high
      rw [low, high]
      have width : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      simp only [copyWords, writeWords]
      have address (a : Word) : a + BitVec.ofNat 64 (8 * (2 * n + 1)) =
          a + BitVec.ofNat 64 (8 * (2 * n)) + 8#64 := by
        rw [hi, BitVec.ofNat_add, ← BitVec.add_assoc]
      rw [← address (pairTarget s), ← address (pairSource s)]
      rfl
    · rw [copied,pc,old.pc,old.pairs,if_neg (by omega : n ≠ 9)]
      simp only [idx.1]
    · rw [copied,src, old.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [copied,dst, old.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [copied,rem,old.pairs]; exact idx.2

end Crypto.BlsAggregateKeys.ARM64
