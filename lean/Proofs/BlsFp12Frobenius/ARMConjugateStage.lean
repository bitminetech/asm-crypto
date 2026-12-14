import Proofs.BlsFp12Frobenius.ARMTables

namespace Crypto.BlsFp12Frobenius.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (readFp2 fp2Region)
open Crypto.BlsFpNeg (Words negateWords)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord writeWords)
open Crypto.BlsFpNeg.ARM64.Standard.Actual (Operands)
open Crypto.BlsFp2Add.ARM64 (original_words)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells)
open Crypto.BlsFp12Conjugate (copiedRegion slice slice_inside)

private theorem nth_read (mem : Arm64.Memory) (ptr : Word) (i : Fin 6) :
    nthWord (readWords mem ptr) i.val = mem.read64 (ptr + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i <;> simp [nthWord, readWords]

theorem copied_memory (s : Arm64.State) (p : Word) (state : s.readReg64 .x11 = s.sp)
    (sourceAt : s.readReg64 .x10 = p)
    (sourceFit : (copiedRegion p 6).Valid) (targetFit : (copiedRegion s.sp 6).Valid)
    (apart : (copiedRegion s.sp 6).Disjoint (copiedRegion p 6))
    (readable : ∀ i : Fin 6, s.mem.canRead (p + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writable : ∀ i : Fin 6, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let t := runDecoded copy s
    t.mem = writeWords s.mem s.sp (readWords s.mem p) ∧ source t = p ∧
      t.pc = s.pc + 24#64 ∧ t.sp = s.sp ∧ t.status = s.status := by
  have src : source s = p := sourceAt
  have dst : target s = s.sp := state
  have fit := copy_frames s
      (src.symm ▸ sourceFit) (dst.symm ▸ targetFit) (src.symm ▸ dst.symm ▸ apart)
      (fun i => src.symm ▸ readable i) (fun i => dst.symm ▸ writable i) 3 (by decide)
  rw [copy_pairs]
  change Copied s (runDecoded (pairs 3) s) 6 at fit
  dsimp only
  refine ⟨?_, fit.source.trans src, fit.pc, fit.sp, fit.live⟩
  rw [fit.memory, dst]
  unfold BlsFpNeg.ARM64.writeWords
  have usingWords : ∀ n, n ≤ 6 →
      Crypto.HMACSHA256.ARM64.writeWords s.mem s.sp (copyWord s) n =
      Crypto.HMACSHA256.ARM64.writeWords s.mem s.sp (nthWord (readWords s.mem p)) n := by
    intro n bound
    induction n with
    | zero => rfl
    | succ n ih =>
      have eq := nth_read s.mem p ⟨n, by omega⟩
      change nthWord (readWords s.mem p) n = s.mem.read64 (p + BitVec.ofNat 64 (8*n)) at eq
      rw [Crypto.HMACSHA256.ARM64.writeWords, Crypto.HMACSHA256.ARM64.writeWords,
        ih (by omega), copyWord, src, eq]
  exact usingWords 6 (by decide)

theorem copied_keeps_upper {m : Arm64.Memory} {p q : Word}
    (writes : (copiedRegion q 6).Valid) (reads : (copiedRegion (p + 48#64) 6).Valid)
    (apart : (copiedRegion q 6).Disjoint (copiedRegion (p + 48#64) 6)) :
    readWords (writeWords m q (readWords m p)) (p + 48#64) =
      readWords m (p + 48#64) := by
  apply original_words
  intro i
  apply caller_outside_delta _ writes
  intro hit
  apply apart _ ⟨hit, ?_⟩
  exact caller_region_contains_offset _ reads i.val i.isLt

theorem conjugate_canonical (a : BlsFp2Add.Coefficients) (can : a.canonical) :
    (⟨a.c0, negateWords a.c1⟩ : BlsFp2Add.Coefficients).canonical := by
  refine ⟨can.1, ?_⟩
  have packed := congrArg (fun x : Nat × Nat => x.2) (conjugate_words a can)
  change (negateWords a.c1).value = (BlsFpNeg.modulus - a.c1.value) % BlsFpNeg.modulus at packed
  rw [packed]
  exact Nat.mod_lt _ BlsFpNeg.modulus_positive

end Crypto.BlsFp12Frobenius.ARM64
