import Proofs.BlsFp12Frobenius.RISCVBasicStages

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion copied_word copied_outside slice slice_valid slice_inside)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop source target)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.ARM64.Imported (caller_region_read caller_region_write)

theorem run_copy (s : CPU) : run copy s = Crypto.AES128CTR.RISCV64.runDecoded copyLoop s := by
  unfold copy
  have unfoldMapped (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
      run (ops.map Op.ordinary) s = Crypto.AES128CTR.RISCV64.runDecoded ops s := by
    induction ops generalizing s with
    | nil => rfl
    | cons op tail ih => exact ih (op.step s)
  exact unfoldMapped _ _

structure CopyLayout {base : Addr} (c : Invocation base) (i : Fin 6) where
  dst : (copiedRegion (scratch c.cpu) 6).Valid
  src : (copiedRegion (laneAddr (input c.cpu) i) 6).Valid
  separate : (copiedRegion (scratch c.cpu) 6).Disjoint (copiedRegion (laneAddr (input c.cpu) i) 6)
  temp : ∀ p, (copiedRegion (scratch c.cpu) 6).Contains p → (temporary c.cpu).Contains p
  input : ∀ p, (copiedRegion (laneAddr (input c.cpu) i) 6).Contains p →
    (BlsFp12Mul.whole (input c.cpu)).Contains p

def copy_layout {base : Addr} (c : Invocation base) (i : Fin 6) : CopyLayout c i := by
  have dst : copiedRegion (scratch c.cpu) 6 = slice (temporary c.cpu) 0 48 := by rw [temporary_region]; simp [copiedRegion, slice, fp2Region]
  have src : copiedRegion (laneAddr (input c.cpu) i) 6 = slice (fp2Region (laneAddr (input c.cpu) i)) 0 48 := by
    simp [copiedRegion, slice, fp2Region]
  have temp (p : Addr) : (copiedRegion (scratch c.cpu) 6).Contains p → (temporary c.cpu).Contains p := by
    rw [dst]
    exact slice_inside _ _ _ (temporary_valid c) (by change 48 ≤ 96; decide) (by decide) p
  have within (p : Addr) : (copiedRegion (laneAddr (input c.cpu) i) 6).Contains p →
      (BlsFp12Mul.whole (input c.cpu)).Contains p := by
    rw [src]
    exact fun h => lane_inside c.inputValid i p (slice_inside _ _ _ (lane_valid c.inputValid i)
      (by change 48 ≤ 96; decide) (by decide) p h)
  refine ⟨?_, ?_, fun p h => c.stackInput p ⟨temporary_inside c p (temp p h.1), within p h.2⟩, temp, within⟩
  · rw [dst]
    exact slice_valid _ _ _ (temporary_valid c) (by change 48 ≤ 96; decide) (by decide)
  · rw [src]
    exact slice_valid _ _ _ (lane_valid c.inputValid i) (by change 48 ≤ 96; decide) (by decide)

def copyTrace (s : CPU) : Nat → List (List Observation)
  | 0 => []
  | n+1 => copyTrace s n ++ observations copy (runCopy s n)

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6500000 in
theorem copy_stage {base : Addr} (c : Invocation base) {s : CPU} {past} (prior : Path base c.cpu past s)
    (i : Fin 6) (pc : s.pc = base + 74#64) (src : source s = laneAddr (input c.cpu) i)
    (dst : target s = scratch c.cpu) (counter : s.reg 7#5 = 6#64) (n : Nat) (fits : n ≤ 6) :
    Path base s (copyTrace s n) (runCopy s n) ∧ CopyEffect s (runCopy s n) n := by
  let geo := copy_layout c i
  have effect (k : Nat) (ok : k ≤ 6) : CopyEffect s (runCopy s k) k :=
    copy_prefix_effect s counter (dst.symm ▸ geo.dst) (src.symm ▸ geo.src)
      (.inr (src.symm ▸ dst.symm ▸ geo.separate)) k ok
  refine ⟨?_, effect n fits⟩
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have before := effect n (by omega)
    have built := ih (by omega)
    have full := prior.append built
    have found : (runCopy s n).pc = base + 74#64 := by rw [before.pc, if_neg (by omega : n ≠ 6), pc]
    have atRead : source (runCopy s n) = laneAddr (input c.cpu) i + BitVec.ofNat 64 (8*n) := by rw [before.src, src]
    have atWrite : target (runCopy s n) = scratch c.cpu + BitVec.ofNat 64 (8*n) := by rw [before.dst, dst]
    have read : (Access.read (source (runCopy s n)) .double).permitted (runCopy s n).mem = true := by
      rw [atRead]
      exact full.read_window c geo.src (fun p h => c.inputRead p (geo.input p h)) (aligned_lane c.inputAligned i)
        (8*n) (by omega) (by change 8*n + 8 ≤ 48; omega)
    have write : (Access.write (target (runCopy s n)) .double).permitted (runCopy s n).mem = true := by
      rw [atWrite]
      exact full.write_window c geo.dst (fun p h => c.stackWrite p (temporary_inside c p (geo.temp p h)))
        (scratch_aligned8 c) (8*n) (by omega) (by change 8*n + 8 ≤ 48; omega)
    have chunk := local_fragment c full fragments_checked.2.2.2.1 found (copy_grants _ read write)
    rw [run_copy] at chunk
    exact built.append chunk

theorem copy_low_words (m : Arm64.Memory) (src dst : Addr) :
    readWords (copyWords m dst src 6) dst = readWords m src := by
  apply words_from_read
  intro j
  rw [copied_word _ _ _ _ _ j.isLt (by decide)]
  fin_cases j <;> simp [readWords, BlsFpNeg.ARM64.nthWord]

end Crypto.BlsFp12Frobenius.RISCV64
