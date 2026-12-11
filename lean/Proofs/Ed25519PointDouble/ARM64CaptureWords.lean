import Proofs.Ed25519PointDouble.ARM64FieldReplay

namespace Crypto.Ed25519.PointDouble.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells frameMem savedRegister)
open Crypto.Ed25519.PublicKey.ARM64 (snapshotCoordinate snapshotSrc snapshotDst)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices readWords_byte)
open Crypto.Ed25519.PointEncode (fields coordinate)
open Crypto.X25519.Add.ARM64 (readWords)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def floor (s : State) := s.sp - 480#64
def frame (s : State) := s.sp - 96#64

theorem stackFloor (s : State) : floor s = (stackRegion s).base + 64#64 := by
  unfold floor stackRegion
  bv_omega

theorem stackFrame (s : State) : frame s = (stackRegion s).base + 448#64 := by
  unfold frame stackRegion
  bv_omega

private theorem inputOutside {base : Word} (c : Invocation base) (i : Nat) (fit : i < 16) (j : Fin 8) :
    let p := (inputRegion c.cpu).base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val
    128 ≤ (p - floor c.cpu).toNat ∧ 96 ≤ (p - frame c.cpu).toNat := by
  dsimp only
  let p := (inputRegion c.cpu).base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val
  have h : (inputRegion c.cpu).Contains p := by
    unfold p
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_region_contains_offset _ c.inputFits
    change 8 * i + j.val < 128
    have := j.isLt
    omega
  constructor
  · have valid : (slice (stackRegion c.cpu) 64 128).Valid :=
      slice_valid c.stackValid (by decide : 64 + 128 ≤ 544) (by decide)
    rw [stackFloor]
    exact caller_outside_delta _ valid p (fun hit => c.stackShared p
        (slice_inside c.stackValid (by decide : 64 + 128 ≤ 544) (by decide) p hit) (.inr (.inr h)))
  · have valid : (slice (stackRegion c.cpu) 448 96).Valid :=
      slice_valid c.stackValid (by decide : 448 + 96 ≤ 544) (by decide)
    rw [stackFrame]
    exact caller_outside_delta _ valid p (fun hit => c.stackShared p
        (slice_inside c.stackValid (by decide : 448 + 96 ≤ 544) (by decide) p hit) (.inr (.inr h)))

def originalWord (s : State) (i : Nat) :=
  s.mem.read64 ((inputRegion s).base + BitVec.ofNat 64 (8 * i))

theorem snapshot_memory {base : Word} (c : Invocation base) (n : Nat) (bound : n ≤ 4) :
    (snapshot (pointersSet c.cpu) n).mem =
      writeWords (frameMem c.cpu 96#64) (floor c.cpu) (originalWord c.cpu) (4 * n) := by
  induction n with
  | zero => exact (pointer_geometry c).2.2.2.2.1
  | succ n ih =>
    let mid := snapshot (pointersSet c.cpu) n
    have r := snapshotPrefix c n (by omega)
    have prior := ih (by omega)
    have src : mid.readReg64 .x0 = (inputRegion c.cpu).base :=
      r.regs.input.trans (pointer_geometry c).2.1
    have dst : mid.readReg64 .x15 = floor c.cpu :=
      r.regs.temp.trans ((pointer_geometry c).2.2.2.1.trans (pointer_geometry c).1)
    have off : (BitVec.ofNat 12 (32 * n)).zeroExtend 64 = BitVec.ofNat 64 (32 * n) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show 32 * n < 4096 by omega)]
    have step := (copyStep mid (32 * n) (snapshotGrants c n (by omega) r)).2
    have exactWord (j : Nat) (fit : j < 4) :
        mid.mem.read64 (snapshotSrc mid .x0 (32 * n) + BitVec.ofNat 64 (8 * j)) =
          originalWord c.cpu (4 * n + j) := by
      rw [snapshotSrc, src, off, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 32 * n + 8 * j = 8 * (4 * n+j) by omega]
      unfold originalWord
      apply read64_eq_of_cells
      intro k
      let p := (inputRegion c.cpu).base + BitVec.ofNat 64 (8 * (4 * n+j)) + BitVec.ofNat 64 k.val
      have outside := inputOutside c (4 * n+j) (by omega) k
      change 128 ≤ (p - floor c.cpu).toNat ∧ 96 ≤ (p - frame c.cpu).toNat at outside
      change mid.mem.cells p = c.cpu.mem.cells p
      rw [show mid.mem = _ from prior, frameMem]
      exact (writeWords_outside _ _ _ _ _ (by omega : 8 * (4 * n) ≤ (p - floor c.cpu).toNat)).trans
        (writeWords_outside _ _ _ _ _ outside.2)
    change (runDecoded (snapshotCoordinate .x0 (32 * n) (32 * n)) mid).mem = _
    rw [step, snapshotDst, dst, off]
    simp only [writeWords, show 4 * (n+1) = 4 * n+4 by omega]
    rw [exactWord 0 (by decide), exactWord 1 (by decide), exactWord 2 (by decide), exactWord 3 (by decide)]
    rw [show mid.mem = _ from prior]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add, show 8 * Nat.mul 4 n = 32 * n by change 8 * (4 * n) = 32 * n; omega, Nat.mul_zero, Nat.add_zero]
    rfl

theorem coordinateMemory (s : State) (p : Word) (k : Fin 4) :
    coordinate (pointAt s p) k = (readWords s.mem (p + BitVec.ofNat 64 (k.val * 32))).bytes := by
  apply Vector.ext
  intro j hj
  simp only [pointAt, coordinate, Vector.getElem_ofFn, BitVec.ofNat_add]
  rw [← BitVec.add_assoc]
  exact (readWords_byte s.mem _ ⟨j, hj⟩).symm

theorem captureWords {base : Word} (c : Invocation base) (k : Fin 4) :
    readWords (captured c.cpu).mem (slotAddress (captured c.cpu) (.local (k.val * 32))) =
      readWords c.cpu.mem ((inputRegion c.cpu).base + BitVec.ofNat 64 (k.val * 32)) := by
  have word (j : Fin 4) :
      (captured c.cpu).mem.read64 (floor c.cpu + BitVec.ofNat 64 (k.val * 32) + BitVec.ofNat 64 (8 * j.val)) =
        c.cpu.mem.read64 ((inputRegion c.cpu).base + BitVec.ofNat 64 (k.val * 32) + BitVec.ofNat 64 (8 * j.val)) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      show k.val * 32 + 8 * j.val = 8 * (4 * k.val+j.val) by omega]
    unfold captured
    rw [snapshot_memory c 4 (by decide)]
    exact writeWords_word _ _ _ 16 _ (by have := k.isLt; have := j.isLt; omega) (by decide)
  simp only [slotAddress, (captured_regs c).2.1]
  unfold readWords
  have w0 := word 0
  have w1 := word 1
  have w2 := word 2
  have w3 := word 3
  simp only [Fin.val_zero, Nat.mul_zero, BitVec.add_zero] at w0
  unfold floor at w0 w1 w2 w3
  exact congrArg₂
    (fun low hi => Crypto.X25519.Add.Words.mk low hi.1 hi.2.1 hi.2.2) w0
    (congrArg₂ Prod.mk w1 (congrArg₂ Prod.mk w2 w3))

end Crypto.Ed25519.PointDouble.ARM64
