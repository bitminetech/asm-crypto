import Proofs.BlsG1Neg.ARM64CopySeries
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.BlsG1Neg.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)

private theorem pair_last (n : Nat) (s : Arm64.State) :
    copiedPairs (n + 1) s = copyPairState (copiedPairs n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (copyPairState s)

private theorem pair_position (n : Nat) (s : Arm64.State) :
    (copiedPairs n s).readReg64 .x11 = s.readReg64 .x11 + BitVec.ofNat 64 (16 * n) ∧
    (copiedPairs n s).readReg64 .x12 = s.readReg64 .x12 + BitVec.ofNat 64 (16 * n) := by
  induction n with
  | zero => simp [copiedPairs]
  | succ n ih =>
    rw [pair_last, (pair_cursors _).1, (pair_cursors _).2, ih.1, ih.2, Nat.mul_succ, BitVec.ofNat_add]
    simp [BitVec.add_assoc]

def copyRegion (addr : Word) (pairs : Nat) : Region := ⟨addr, 16 * pairs⟩

set_option maxRecDepth 8192 in
theorem copy_pairs_memory (n : Nat) (s : Arm64.State)
    (srcValid : (copyRegion (s.readReg64 .x11) n).Valid)
    (dstValid : (copyRegion (s.readReg64 .x12) n).Valid)
    (disjoint : (copyRegion (s.readReg64 .x11) n).Disjoint (copyRegion (s.readReg64 .x12) n)) :
    (copiedPairs n s).mem = writeWords s.mem (s.readReg64 .x12)
      (fun i => s.mem.read64 (s.readReg64 .x11 + BitVec.ofNat 64 (8 * i))) (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let src := s.readReg64 .x11
    let dst := s.readReg64 .x12
    let previous := copiedPairs n s
    let original (i : Nat) := s.mem.read64 (src + BitVec.ofNat 64 (8 * i))
    have srcV : (copyRegion src n).Valid := by
      change src.toNat + 16 * n ≤ 2 ^ 64
      change src.toNat + 16 * (n + 1) ≤ 2 ^ 64 at srcValid
      omega
    have dstV : (copyRegion dst n).Valid := by
      change dst.toNat + 16 * n ≤ 2 ^ 64
      change dst.toNat + 16 * (n + 1) ≤ 2 ^ 64 at dstValid
      omega
    have shrink (p : Word) (base : Word) (h : (copyRegion base n).Contains p) :
        (copyRegion base (n + 1)).Contains p := by
      change base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 16 * n at h
      change base.toNat ≤ p.toNat ∧ p.toNat < base.toNat + 16 * (n + 1)
      omega
    have old := ih srcV dstV (fun p h => disjoint p ⟨shrink p _ h.1, shrink p _ h.2⟩)
    have unchanged (i : Nat) (inside : i < 2 * (n + 1)) :
        previous.mem.read64 (src + BitVec.ofNat 64 (8 * i)) = original i := by
      apply read64_eq_of_cells
      intro byte
      let p := src + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 byte.val
      have inSource : (copyRegion src (n + 1)).Contains p := by
        dsimp [p]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ srcValid _ (by
          change 8 * i + byte.val < 16 * (n + 1)
          have := byte.isLt
          omega)
      have outside := caller_outside_delta _ dstV p (fun h => disjoint p ⟨inSource, shrink p _ h⟩)
      change previous.mem.cells p = s.mem.cells p
      change previous.mem = writeWords s.mem dst original (2 * n) at old
      rw [old]
      exact writeWords_outside _ _ _ _ _ (by change 16 * n ≤ (p - dst).toNat at outside; omega)
    have first : previous.mem.read64 (src + BitVec.ofNat 64 (16 * n)) = original (2 * n) := by
      simpa only [show 8 * (2 * n) = 16 * n by omega] using unchanged (2 * n) (by omega)
    have second : previous.mem.read64 (src + BitVec.ofNat 64 (16 * n) + 8#64) = original (2 * n + 1) := by
      have eq : src + BitVec.ofNat 64 (16 * n) + 8#64 = src + BitVec.ofNat 64 (8 * (2 * n + 1)) := by
        rw [show 8 * (2 * n + 1) = 16 * n + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]
      rw [eq]
      exact unchanged _ (by omega)
    have positions := pair_position n s
    have width : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    have dstFirst : dst + BitVec.ofNat 64 (8 * (2 * n)) = dst + BitVec.ofNat 64 (16 * n) := by
      rw [show 8 * (2 * n) = 16 * n by omega]
    have dstSecond : dst + BitVec.ofNat 64 (8 * (2 * n + 1)) =
        dst + BitVec.ofNat 64 (16 * n) + 8#64 := by
      rw [show 8 * (2 * n + 1) = 16 * n + 8 by omega, BitVec.ofNat_add, BitVec.add_assoc]
    change previous.mem = writeWords s.mem dst original (2 * n) at old
    rw [pair_last, pair_memory]
    change copyPairMemory previous.mem (previous.readReg64 .x11) (previous.readReg64 .x12) = _
    rw [positions.1, positions.2]
    change copyPairMemory previous.mem (src + BitVec.ofNat 64 (16 * n))
      (dst + BitVec.ofNat 64 (16 * n)) = writeWords s.mem dst original (2 * (n + 1))
    unfold copyPairMemory
    rw [first, second, old, width, writeWords, writeWords, dstFirst, dstSecond]

end Crypto.BlsG1Neg.ARM64
