import Proofs.Ed25519PointAdd.ARM64Capture
import Proofs.Ed25519PointEncode.ARM64FieldValue

namespace Crypto.Ed25519.PointAdd.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells frameMem savedRegister)
open Crypto.Ed25519.PublicKey.ARM64 (snapshotCoordinate snapshotSrc snapshotDst)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices readWords_byte)
open Crypto.Ed25519.PointEncode (fields coordinate)
open Crypto.X25519.Add.ARM64 (readWords)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def floor (s : State) := s.sp - 672#64
def frame (s : State) := s.sp - 96#64

theorem stackFloor (s : State) : floor s = (stackRegion s).base + 64#64 := by
  unfold floor stackRegion
  bv_omega

theorem stackFrame (s : State) : frame s = (stackRegion s).base + 640#64 := by
  unfold frame stackRegion
  bv_omega

def readArea (s : State) (n : Nat) : Region := if n < 4 then inputRegion s else rightRegion s

theorem sourceAddress (s : State) (n : Nat) :
    s.readReg64 (source n) = (readArea s n).base := by
  by_cases h : n < 4 <;> simp [source, readArea, h, inputRegion, rightRegion]

private theorem inputOutside {base : Word} (c : Invocation base) (n i : Nat) (fit : i < 16) (j : Fin 8) :
    let p := (readArea c.cpu n).base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val
    256 ≤ (p - floor c.cpu).toNat ∧ 96 ≤ (p - frame c.cpu).toNat := by
  dsimp only
  let p := (readArea c.cpu n).base + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val
  have h : (inputRegion c.cpu).Contains p ∨ (rightRegion c.cpu).Contains p := by
    have atByte (r : Region) (eq : readArea c.cpu n = r) (valid : r.Valid) (extent : r.bytes = 128) :
        r.Contains p := by
      unfold p
      rw [eq, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply caller_region_contains_offset _ valid
      rw [extent]
      have := j.isLt
      omega
    by_cases lhs : n < 4
    · exact .inl (atByte _ (if_pos lhs) c.inputFits rfl)
    · exact .inr (atByte _ (if_neg lhs) c.rightFits rfl)
  have outside : ¬(stackRegion c.cpu).Contains p := fun hp =>
    c.stackShared p hp (.inr (.inr (h.elim Or.inl (fun right => .inr (.inl right)))))
  constructor
  · have valid : (slice (stackRegion c.cpu) 64 256).Valid :=
      slice_valid c.stackValid (by decide : 64 + 256 ≤ 736) (by decide)
    rw [stackFloor]
    exact caller_outside_delta _ valid p (fun hit => outside
        (slice_inside c.stackValid (by decide : 64 + 256 ≤ 736) (by decide) p hit))
  · have valid : (slice (stackRegion c.cpu) 640 96).Valid :=
      slice_valid c.stackValid (by decide : 640 + 96 ≤ 736) (by decide)
    rw [stackFrame]
    exact caller_outside_delta _ valid p (fun hit => outside
        (slice_inside c.stackValid (by decide : 640 + 96 ≤ 736) (by decide) p hit))

def originalWord (s : State) (i : Nat) :=
  s.mem.read64 ((readArea s (i / 4)).base + BitVec.ofNat 64 (8 * (i % 16)))

theorem snapshot_memory {base : Word} (c : Invocation base) (n : Nat) (bound : n ≤ 8) :
    (snapshot (pointersSet c.cpu) n).mem =
      writeWords (frameMem c.cpu 96#64) (floor c.cpu) (originalWord c.cpu) (4 * n) := by
  induction n with
  | zero => exact (pointer_geometry c).2.2.2.2.2.1
  | succ n ih =>
    let mid := snapshot (pointersSet c.cpu) n
    have r := snapshotPrefix c n (by omega)
    have prior := ih (by omega)
    have src : mid.readReg64 (source n) = (readArea c.cpu n).base := by
      rw [← sourceAddress]
      by_cases h : n < 4
      · simp only [source, if_pos h]; exact r.regs.input.trans (pointer_geometry c).2.1
      · simp only [source, if_neg h]; exact r.regs.right.trans (pointer_geometry c).2.2.1
    have dst : mid.readReg64 .x15 = floor c.cpu :=
      r.regs.temp.trans ((pointer_geometry c).2.2.2.2.1.trans (pointer_geometry c).1)
    have off : (BitVec.ofNat 12 (32 * n)).zeroExtend 64 = BitVec.ofNat 64 (32 * n) := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show 32 * n < 4096 by omega)]
    have sourceOff : (BitVec.ofNat 12 (sourceOffset n)).zeroExtend 64 =
        BitVec.ofNat 64 (sourceOffset n) := by
      apply BitVec.eq_of_toNat_eq
      simp [sourceOffset, BitVec.toNat_ofNat]
      omega
    have step := (copyStep mid n (snapshotGrants c n (by omega) r)).2
    have exactWord (j : Nat) (fit : j < 4) :
        mid.mem.read64 (snapshotSrc mid (source n) (sourceOffset n) + BitVec.ofNat 64 (8 * j)) =
          originalWord c.cpu (4 * n + j) := by
      rw [snapshotSrc, src, sourceOff, BitVec.add_assoc, ← BitVec.ofNat_add]
      unfold originalWord
      rw [show (4*n+j)/4 = n by omega, show sourceOffset n + 8*j = 8*((4*n+j)%16) by unfold sourceOffset; omega]
      apply read64_eq_of_cells
      intro k
      let p := (readArea c.cpu n).base + BitVec.ofNat 64 (8 * ((4 * n+j) % 16)) + BitVec.ofNat 64 k.val
      have outside := inputOutside c n ((4 * n+j) % 16) (by omega) k
      change 256 ≤ (p - floor c.cpu).toNat ∧ 96 ≤ (p - frame c.cpu).toNat at outside
      change mid.mem.cells p = c.cpu.mem.cells p
      rw [show mid.mem = _ from prior, frameMem]
      exact (writeWords_outside _ _ _ _ _ (by omega : 8 * (4 * n) ≤ (p - floor c.cpu).toNat)).trans
        (writeWords_outside _ _ _ _ _ outside.2)
    change (runDecoded (snapshotCoordinate (source n) (sourceOffset n) (32 * n)) mid).mem = _
    rw [step, snapshotDst, dst, off]
    simp only [writeWords]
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

theorem captureWords {base : Word} (c : Invocation base) (k : Fin 8) :
    readWords (captured c.cpu).mem (slotAddress base (captured c.cpu) (.local (k.val * 32))) =
      readWords c.cpu.mem ((readArea c.cpu k.val).base + BitVec.ofNat 64 (sourceOffset k.val)) := by
  have word (j : Fin 4) :
      (captured c.cpu).mem.read64 (floor c.cpu + BitVec.ofNat 64 (k.val * 32) + BitVec.ofNat 64 (8 * j.val)) =
        c.cpu.mem.read64 ((readArea c.cpu k.val).base + BitVec.ofNat 64 (sourceOffset k.val) +
          BitVec.ofNat 64 (8 * j.val)) := by
    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
      show k.val * 32 + 8 * j.val = 8 * (4 * k.val+j.val) by omega]
    unfold captured
    rw [snapshot_memory c 8 (by decide)]
    rw [writeWords_word _ _ _ 32 _ (by have := k.isLt; have := j.isLt; omega) (by decide)]
    unfold originalWord sourceOffset
    have := j.isLt
    rw [show (4*k.val+j.val)/4 = k.val by omega, show 8*((4*k.val+j.val)%16) = 32*(k.val%4)+8*j.val by omega]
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

end Crypto.Ed25519.PointAdd.ARM64
