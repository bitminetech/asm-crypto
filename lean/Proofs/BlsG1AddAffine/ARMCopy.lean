import Proofs.BlsG1AddAffine.ARMCode
import Proofs.BlsFp12Conjugate.ARMCopy
import Proofs.BlsG1Neg.ARM64CopyTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted addImm run_append)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords source_word)
open Crypto.BlsFp12Conjugate.ARM64 (Copied pairTarget pairSource copyPair copy_pair)
open Crypto.BlsG1Neg.ARM64 (WordGrants pairCode pairEventsSeries series_events)

set_option maxRecDepth 10000 in
theorem copy_prefix (s : Arm64.State) (bound : Nat)
    (d : (copiedRegion (pairTarget s) (2 * bound)).Valid) (r : (copiedRegion (pairSource s) (2 * bound)).Valid)
    (shares : pairTarget s = pairSource s ∨
      (copiedRegion (pairTarget s) (2 * bound)).Disjoint (copiedRegion (pairSource s) (2 * bound)))
    (readable : ∀ i : Fin (2 * bound), s.mem.canRead (pairSource s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writable : ∀ i : Fin (2 * bound), s.mem.canWrite (pairTarget s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (n : Nat) (fits : n ≤ bound) :
    Copied s (runDecoded (List.replicate n copyPair).flatten s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [runDecoded], by simp [runDecoded], by simp [runDecoded], rfl, rfl, rfl, rfl⟩
  | succ n ih =>
    let mid := runDecoded (List.replicate n copyPair).flatten s
    have old := ih (by omega)
    have lo : 8 * (2 * n) = 16 * n := by omega
    have hi : 8 * (2 * n + 1) = 16 * n + 8 := by omega
    have fitLow : 2 * n < 2 * bound := by omega
    have fitHigh : 2 * n + 1 < 2 * bound := by omega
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
    obtain ⟨memory, src, dst, pc, live, stack, dstSaved, srcSaved⟩ := copy_pair mid rl rh wl wh
    simp only [List.replicate_succ', List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.append_nil, run_append]
    refine ⟨?_, ?_, ?_, ?_, live.trans old.live, stack.trans old.stack,
      dstSaved.trans old.dstSaved, srcSaved.trans old.srcSaved⟩
    · rw [memory, old.memory, old.source, old.target, ← lo]
      have low := source_word s.mem (pairTarget s) (pairSource s) (2 * n) (2 * n) (2 * bound) d r shares
        (Nat.le_refl _) fitLow
      have high := source_word s.mem (pairTarget s) (pairSource s) (2 * n) (2 * n + 1) (2 * bound) d r shares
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
    · rw [pc, old.pc, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [src, old.source, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]
    · rw [dst, old.target, Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc]

end Crypto.BlsG1AddAffine.ARM64
