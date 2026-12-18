import Proofs.BlsMillerAdd.ARMRound
import Proofs.BlsFp12Conjugate.CopyMemory
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsMillerAdd.ARM64

open Arm64 (State)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted addImm run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word)

def copied (s : State) : Nat → State
  | 0 => s
  | n + 1 => runDecoded copyCycle (copied s n)

structure Copied (s out : State) (total n : Nat) : Prop where
  memory : out.mem = copyWords s.mem (pairTarget s) (pairSource s) (2 * n)
  pc : out.pc = (if n = total then s.pc + 16#64 else s.pc)
  source : pairSource out = pairSource s + BitVec.ofNat 64 (16 * n)
  target : pairTarget out = pairTarget s + BitVec.ofNat 64 (16 * n)
  live : out.status = s.status
  stack : out.sp = s.sp
  output : out.readReg64 .x20 = s.readReg64 .x20
  key : out.readReg64 .x21 = s.readReg64 .x21
  count : out.readReg64 .x22 = s.readReg64 .x22
  work : out.readReg64 .x23 = s.readReg64 .x23
  line : out.readReg64 .x19 = s.readReg64 .x19
  pairs : out.readReg64 .x13 = BitVec.ofNat 64 (total - n)

private theorem counter (total n : Nat) (short : total ≤ 18) (lt : n < total) :
    (BitVec.ofNat 64 (total - n) = 1#64 ↔ n + 1 = total) ∧
    BitVec.ofNat 64 (total - n) - 1#64 = BitVec.ofNat 64 (total - (n+1)) := by
  have h : total - n = total - (n+1) + 1 := by omega
  constructor
  · rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    change total - n = 1 ↔ _
    omega
  · rw [h, BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _

set_option maxRecDepth 10000 in
theorem copy_prefix (s : Arm64.State) (total : Nat) (positive : 0 < total) (short : total ≤ 18)
    (pairs : s.readReg64 .x13 = BitVec.ofNat 64 total)
    (d : (copiedRegion (pairTarget s) (2 * total)).Valid) (r : (copiedRegion (pairSource s) (2 * total)).Valid)
    (shares : pairTarget s = pairSource s ∨
      (copiedRegion (pairTarget s) (2 * total)).Disjoint (copiedRegion (pairSource s) (2 * total)))
    (readable : ∀ i : Fin (2 * total), s.mem.canRead (pairSource s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writable : ∀ i : Fin (2 * total), s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (fits : n ≤ total) :
    Copied s (copied s n) total n := by
  induction n with
  | zero => exact ⟨rfl, by rw [if_neg (by omega)]; rfl, by simp [copied], by simp [copied], rfl, rfl, rfl, rfl, rfl, rfl, rfl, pairs⟩
  | succ n ih =>
    let mid := copied s n
    have old := ih (by omega)
    have lo : 8 * (2 * n) = 16 * n := by omega
    have hi : 8 * (2 * n + 1) = 16 * n + 8 := by omega
    have fitLow : 2 * n < 2 * total := by omega
    have fitHigh : 2 * n + 1 < 2 * total := by omega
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
    obtain ⟨memory, src, dst, pc, live, stack, out, key, count, work, line, rem⟩ := pair_step mid rl rh wl wh
    have idx := counter total n short (by omega)
    refine ⟨?_, ?_, ?_, ?_, live.trans old.live, stack.trans old.stack,
      out.trans old.output, key.trans old.key, count.trans old.count,
      work.trans old.work, line.trans old.line, ?_⟩
    · rw [copied,memory, old.memory, old.source, old.target, ← lo]
      have low := source_word s.mem (pairTarget s) (pairSource s) (2 * n) (2 * n) (2 * total) d r shares
        (Nat.le_refl _) fitLow
      have high := source_word s.mem (pairTarget s) (pairSource s) (2 * n) (2 * n + 1) (2 * total) d r shares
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
    · rw [copied,pc,old.pc,old.pairs,if_neg (by omega : n ≠ total)]
      simp only [idx.1]
    · rw [copied,src, old.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [copied,dst, old.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [copied,rem,old.pairs]; exact idx.2

#print axioms copy_prefix

end Crypto.BlsMillerAdd.ARM64
