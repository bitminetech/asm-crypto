import Proofs.BlsFp2Mul.ARMProductBoundary

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFpNeg (modulus)
open Crypto.ARM64.Imported (runDecoded caller_outside_delta caller_region_contains_offset)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

attribute [local irreducible] runDecoded

set_option maxRecDepth 14000 in
set_option maxHeartbeats 14000000 in
theorem prepare_products (s : Arm64.State) (b : ProductBoundary s)
    (a0 a1 b0 b1 : Nat)
    (ea0 : pack (coefficient s.mem (s.readReg64 .x1) 0) = a0)
    (ea1 : pack (coefficient s.mem (s.readReg64 .x1) 1) = a1)
    (eb0 : pack (coefficient s.mem (s.readReg64 .x2) 0) = b0)
    (eb1 : pack (coefficient s.mem (s.readReg64 .x2) 1) = b1)
    (ha0 : a0 < modulus) (ha1 : a1 < modulus) (hb0 : b0 < modulus) (hb1 : b1 < modulus) :
    PreparedProducts s (runDecoded (preparesProducts) s) a0 a1 b0 b1 := by
  let first := runDecoded firstTerm s
  let second := runDecoded secondTerm first
  let cross := runDecoded crossTerm second
  obtain ⟨p0⟩ := first_term s b.aligned (fun _ some => b.readLeft _ (by omega))
    (fun _ some => b.readRight _ (by omega)) (fun _ some => b.writeScratch _ (by omega))
  have m0 : first.mem = _ := p0.memory
  have stack0 : first.sp = s.sp := p0.stack
  have a0p : first.readReg64 .x26 = s.readReg64 .x1 := p0.left
  have b0p : first.readReg64 .x28 = s.readReg64 .x2 := p0.right
  have out0 := write_work_outside s.mem s b.scratch 0 12 (by decide) (by decide) p0.words
  have frame0 (p : Word) (outside : ¬(workRegion s).Contains p) : first.mem.cells p = s.mem.cells p := by
    rw [m0]
    exact out0 p outside
  have scratchR0 : ReadWords first.mem s.sp 36 := by rw [m0]; exact keep_read s _ _ _ 0 _ b.readScratch
  have scratchW0 : WriteWords first.mem s.sp 36 := by rw [m0]; exact keep_write s _ _ _ 0 _ b.writeScratch
  have left0 : ReadWords first.mem (s.readReg64 .x1) 12 := by rw [m0]; exact keep_read s _ _ _ 0 _ b.readLeft
  have right0 : ReadWords first.mem (s.readReg64 .x2) 12 := by rw [m0]; exact keep_read s _ _ _ 0 _ b.readRight
  obtain ⟨p1⟩ := second_term first (stack0 ▸ b.aligned)
    (by rw [a0p]; exact sub_read (offset := 6) left0 (by decide))
    (by rw [b0p]; exact sub_read (offset := 6) right0 (by decide))
    (by rw [stack0]; exact sub_write (offset := 12) scratchW0 (by decide))
  have m1 : second.mem = writeWords first.mem (s.sp + 96#64) p1.words 12 := by
    have actual : second.mem = _ := p1.memory
    rwa [stack0] at actual
  have stack1 : second.sp = s.sp := p1.stack.trans stack0
  have a1p : second.readReg64 .x26 = s.readReg64 .x1 := p1.left.trans a0p
  have b1p : second.readReg64 .x28 = s.readReg64 .x2 := p1.right.trans b0p
  have frame1 (p : Word) (outside : ¬(workRegion s).Contains p) : second.mem.cells p = s.mem.cells p := by
    rw [m1]
    exact (write_work_outside first.mem s b.scratch 96 12 (by decide) (by decide) p1.words p outside).trans (frame0 p outside)
  have scratchR1 : ReadWords second.mem s.sp 36 := by rw [m1]; exact keep_read s _ _ _ 96 _ scratchR0
  have scratchW1 : WriteWords second.mem s.sp 36 := by rw [m1]; exact keep_write s _ _ _ 96 _ scratchW0
  have left1 : ReadWords second.mem (second.readReg64 .x26) 12 := by
    rw [m1, a1p]
    exact keep_read s _ _ _ 96 _ left0
  have right1 : ReadWords second.mem (second.readReg64 .x28) 12 := by
    rw [m1, b1p]
    exact keep_read s _ _ _ 96 _ right0
  have origA (i : Fin 2) :
      coefficient second.mem (second.readReg64 .x26) i = coefficient s.mem (s.readReg64 .x1) i := by
    rw [a1p]
    exact restore_input b.left b.leftApart frame1 i
  have origB (i : Fin 2) :
      coefficient second.mem (second.readReg64 .x28) i = coefficient s.mem (s.readReg64 .x2) i := by
    rw [b1p]
    exact restore_input b.right b.rightApart frame1 i
  obtain ⟨p2⟩ := cross_term second (stack1 ▸ b.aligned) left1 right1
    (by rw [crossAddress, stack1]; exact sub_read (offset := 24) scratchR1 (by decide))
    (by rw [crossAddress, stack1]; exact sub_write (offset := 24) scratchW1 (by decide))
    a0 a1 b0 b1
    (by simpa [coefficient] using (congrArg pack (origA 0)).trans ea0)
    (by simpa [coefficient] using (congrArg pack (origA 1)).trans ea1)
    (by simpa [coefficient] using (congrArg pack (origB 0)).trans eb0)
    (by simpa [coefficient] using (congrArg pack (origB 1)).trans eb1)
    ha0 ha1 hb0 hb1
  have m2 : cross.mem =
      writeWords (writeWords second.mem (s.sp + 192#64) p2.temporary 6) (s.sp + 192#64) p2.words 12 := by
    have native : cross.mem = _ := p2.memory
    rwa [crossAddress, stack1] at native
  have stack2 : cross.sp = s.sp := p2.stack.trans stack1
  have scratchVal0 : pack (readWords first.mem s.sp 12) = a0*b0 := by
    have value : pack (readWords first.mem (first.sp + 0#64) 12) = _ := p0.result
    rw [stack0, BitVec.add_zero] at value
    have x : pack (readWords s.mem (s.readReg64 .x1) 6) = a0 := by simpa [coefficient] using ea0
    have y : pack (readWords s.mem (s.readReg64 .x2) 6) = b0 := by simpa [coefficient] using eb0
    exact value.trans (congrArg₂ (· * ·) x y)
  have scratchVal1 : pack (readWords second.mem (s.sp + 96#64) 12) = a1*b1 := by
    have value : pack (readWords second.mem (second.sp + 96#64) 12) = _ := p1.result
    have fromA := congrArg pack (restore_input b.left b.leftApart frame0 1)
    have fromB := congrArg pack (restore_input b.right b.rightApart frame0 1)
    have x : pack (readWords first.mem (first.readReg64 .x26 + 48#64) 6) = a1 := by
      rw [a0p]
      simpa [coefficient] using fromA.trans ea1
    have y : pack (readWords first.mem (first.readReg64 .x28 + 48#64) 6) = b1 := by
      rw [b0p]
      simpa [coefficient] using fromB.trans eb1
    rw [stack1] at value
    exact value.trans (congrArg₂ (· * ·) x y)
  have other (m : Arm64.Memory) (so sn wo wn : Nat) (w : Nat → Word)
      (hso : so + 8*sn ≤ 288) (hw : wo+8*wn ≤ 288) (sa : 0 < sn) (wa : 0 < wn)
      (apart : (slice (workRegion s) so (8*sn)).Disjoint (slice (workRegion s) wo (8*wn))) :
      readWords (writeWords m (s.sp + BitVec.ofNat 64 wo) w wn)
        (s.sp + BitVec.ofNat 64 so) sn = readWords m (s.sp + BitVec.ofNat 64 so) sn :=
    readWords_other m _ _ _ _ w (word_slice_valid b.scratch hso sa) (word_slice_valid b.scratch hw wa) apart
  have aSheet (m : Arm64.Memory) (w : Nat → Word) :
      readWords (writeWords m (s.sp + 96#64) w 12) s.sp 12 = readWords m s.sp 12 := by
    simpa using other m 0 12 96 12 w (by decide) (by decide) (by decide) (by decide)
      (slices_disjoint _ _ _ _ _ b.scratch (by decide) (by change _ ≤ 288; decide) (by decide) (by decide))
  have bSheet (m : Arm64.Memory) (so : Nat) (w : Nat → Word) (n : Nat)
      (soFits : so + 96 ≤ 192) (nFits : 8*n ≤ 96) (positive : 0 < n) :
      readWords (writeWords m (s.sp + 192#64) w n) (s.sp + BitVec.ofNat 64 so) 12 =
        readWords m (s.sp + BitVec.ofNat 64 so) 12 :=
    other m so 12 192 n w (by omega) (by omega) (by decide) positive
      (slices_disjoint _ _ _ _ _ b.scratch soFits (by change 192+8*n ≤ 288; omega) (by decide) (by omega))
  simp only [preparesProducts, run_append]
  refine ⟨?_, ?_, ?_, ?_, stack2, p2.status.trans (p1.running.trans p0.running),
    p2.destination.trans (p1.destination.trans p0.destination), p2.link.trans (p1.link.trans p0.link), ?_⟩
  · change pack (readWords cross.mem cross.sp 12) = _
    rw [stack2, m2,
      show readWords _ s.sp 12 = readWords _ s.sp 12 by
        simpa using (bSheet (writeWords second.mem (s.sp + 192#64) p2.temporary 6) 0 p2.words 12
          (by decide) (by decide) (by decide)),
      show readWords (writeWords second.mem (s.sp + 192#64) p2.temporary 6) s.sp 12 = _ by
        simpa using bSheet second.mem 0 p2.temporary 6 (by decide) (by decide) (by decide),
      m1, aSheet, scratchVal0]
  · change pack (readWords cross.mem (cross.sp + 96#64) 12) = _
    rw [stack2, m2, bSheet _ 96 _ _ (by decide) (by decide) (by decide),
      bSheet _ 96 _ _ (by decide) (by decide) (by decide), scratchVal1]
  · change pack (readWords cross.mem (crossAddress cross) 12) = _
    exact p2.result
  · intro p outside
    change cross.mem.cells p = _
    rw [m2]
    exact (write_work_outside _ s b.scratch 192 12 (by decide) (by decide) _ p outside).trans
      ((write_work_outside _ s b.scratch 192 6 (by decide) (by decide) _ p outside).trans (frame1 p outside))
  · change ReadWords cross.mem cross.sp 36
    rw [stack2, m2]
    exact keep_read s _ _ _ 192 _ (fun i hi => writeWords_canRead _ _ _ _ _ _ (scratchR1 i hi))

end Crypto.BlsFp2Mul.ARM64
