import Proofs.BlsFp2Add.X86Serial
import Proofs.BlsFp2Add.ARMEqual

namespace Crypto.BlsFp2Add.X86_64

open X86
open Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsFpNeg.ARM64 (nthWord readWords writeWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2Add.ARM64 (lowOutside original_words words_from_read)
open Crypto.BlsFpSub (addLimbs)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase store64_outside frame_saved_memory frame_saved_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

theorem outside_scratch_and_output (s : Cpu) (b : Boundary s) (p : Val)
    (outside : 96 ≤ (p - (destination s).base).toNat)
    (frame : 64 ≤ (p - (scratch s).base).toNat) :
    (highReturn s).mem.read p = s.mem.read p := by
  have pushedDistance : 48 ≤ (p - savedBase s).toNat := by
    have shift : savedBase s = (scratch s).base + 16#64 := by
      simp [savedBase, scratch, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [shift, ← BitVec.sub_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    change 48 ≤ (2 ^ 64 - 16 + (p - (scratch s).base).toNat) % 2 ^ 64
    have limit := (p - (scratch s).base).isLt
    omega
  exact (saved_byte s b p outside (Nat.le_trans (by decide : 8 ≤ 64) frame)).trans
    (by rw [← frame_saved_memory .entry]; exact frame_saved_outside .entry s p pushedDistance)

private theorem high_entry_read (s : Cpu) (b : Boundary s) :
    readWords (byteView (highCall s).mem) (destination s).base =
      readWords (byteView (lowReturn s).mem) (destination s).base := by
  apply words_from_read
  intro i
  have word : (byteView (highCall s).mem).read64 ((destination s).base + BitVec.ofNat 64 (8 * i.val)) =
      (byteView (lowReturn s).mem).read64 ((destination s).base + BitVec.ofNat 64 (8 * i.val)) := by
    rw [← byteView_read64, ← byteView_read64]
    apply Mem.readN_congr
    intro j hi
    change j < 8 at hi
    let p := (destination s).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j
    have held : (destination s).Contains p := by
      rw [show p = (destination s).base + BitVec.ofNat 64 (8 * i.val + j) by
        simp only [p, BitVec.ofNat_add, BitVec.add_assoc]]
      apply caller_region_contains_offset _ b.dstValid
      change 8 * i.val + j < 96
      have iFit := i.isLt
      omega
    have outside : 64 ≤ (p - (scratch s).base).toNat :=
      caller_outside_delta _ b.scratchValid p (fun over => b.scratchResult _ ⟨over, held⟩)
    rw [high_mem s b]
    exact store64_outside _ _ _ _ (Nat.le_trans (by decide : 8 ≤ 64) outside)
  rw [word]
  fin_cases i <;> simp [readWords, nthWord, BitVec.add_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem final_words (s : Cpu) (b : Boundary s) :
    readCoefficients (fullRun s) (destination s).base = carried s := by
  let p := (destination s).base
  let m := byteView (fullRun s).mem
  let base := byteView (highCall s).mem
  let low := byteView (lowCall s).mem
  let a := readCoefficients s (left s).base
  let z := readCoefficients s (right s).base
  let lowDraft := writeWords low p (addLimbs a.c0 z.c0).1
  let highDraft := writeWords base (p + 48#64) (addLimbs a.c1 z.c1).1
  have final : m = writeWords highDraft (p + 48#64) (carried s).c1 := (serial s b).memory
  have initial : byteView (lowReturn s).mem = writeWords lowDraft p (carried s).c0 := (lower_effect s b).memory
  have lo : readWords m p = (carried s).c0 := by
    calc
      _ = readWords highDraft p := by
        rw [final]
        exact original_words _ _ _ _ (lowOutside p)
      _ = readWords base p := original_words _ _ _ _ (lowOutside p)
      _ = readWords (byteView (lowReturn s).mem) p := high_entry_read s b
      _ = _ := by
        rw [initial]
        apply words_from_read
        intro i
        exact writeWords_word lowDraft p (nthWord (carried s).c0) 6 i.val i.isLt (by decide)
  have hi : readWords m (p + 48#64) = (carried s).c1 := by
    rw [final]
    apply words_from_read
    intro i
    exact writeWords_word highDraft (p + 48#64) (nthWord (carried s).c1) 6 i.val i.isLt (by decide)
  change Coefficients.mk (memoryWords (fullRun s) p) (memoryWords (fullRun s) (p + 48#64)) = _
  rw [mem_layout, mem_layout, lo, hi]

end Crypto.BlsFp2Add.X86_64
