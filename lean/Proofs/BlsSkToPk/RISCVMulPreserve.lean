import Proofs.BlsSkToPk.RISCVMulMemory
import Proofs.BlsG1Mul.RISCVStandardCaptureMemory
import Proofs.BlsG1Mul.RISCVStandardSharedFrame

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.BlsG1Mul.Standard.RISCV64 (DoubleCode AddCode activeStack)
open Crypto.RISCV64.Linked (Replay)
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem stable_word_preserved (s t : CPU) (r : Region)
    (valid : r.Valid) (apart : (layoutAt s).area.Disjoint r)
    (frame : ∀ p, ¬(layoutAt s).area.Contains p → t.mem.cells p = s.mem.cells p)
    (offset : Nat) (fit : offset + 8 ≤ r.bytes) :
    t.mem.read64 (r.base + BitVec.ofNat 64 offset) =
      s.mem.read64 (r.base + BitVec.ofNat 64 offset) := by
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply frame
  intro inside
  apply apart _ ⟨inside, ?_⟩
  exact caller_region_contains_offset r valid _ (by have := j.isLt; omega)

theorem stable_words_preserved (s t : CPU) (r : Region)
    (valid : r.Valid) (apart : (layoutAt s).area.Disjoint r)
    (frame : ∀ p, ¬(layoutAt s).area.Contains p → t.mem.cells p = s.mem.cells p)
    (size : 48 ≤ r.bytes) : readWords t.mem r.base = readWords s.mem r.base := by
  have h0 := stable_word_preserved s t r valid apart frame 0 (by omega)
  have h1 := stable_word_preserved s t r valid apart frame 8 (by omega)
  have h2 := stable_word_preserved s t r valid apart frame 16 (by omega)
  have h3 := stable_word_preserved s t r valid apart frame 24 (by omega)
  have h4 := stable_word_preserved s t r valid apart frame 32 (by omega)
  have h5 := stable_word_preserved s t r valid apart frame 40 (by omega)
  simp [readWords] at h0 ⊢
  rw [h0, h1, h2, h3, h4, h5]
  simp


theorem double_code_preserved (entry s t old new : CPU) {events}
    (run : Replay (imagesAt entry) s events t)
    (oldMem : old.mem = s.mem) (newMem : new.mem = t.mem)
    (stack : activeStack new = activeStack old) (pc : new.pc = old.pc)
    (frame : ∀ p, ¬(layoutAt s).area.Contains p → t.mem.cells p = s.mem.cells p)
    (poolApart : ∀ op, (layoutAt s).area.Disjoint (Crypto.BlsG1Double.Standard.RISCV64.poolRegion old op))
    (placed : Crypto.BlsG1Double.Standard.RISCV64.Placed new new)
    (code : DoubleCode old) : DoubleCode new := by
  have region (op) : Crypto.BlsG1Double.Standard.RISCV64.poolRegion new op =
      Crypto.BlsG1Double.Standard.RISCV64.poolRegion old op := by
    cases op <;> simp only [Crypto.BlsG1Double.Standard.RISCV64.poolRegion, pc]
  have extent (r) : Crypto.BlsG1Double.Standard.RISCV64.extent new r =
      Crypto.BlsG1Double.Standard.RISCV64.extent old r := by
    cases r <;> simp only [Crypto.BlsG1Double.Standard.RISCV64.extent,
      Crypto.BlsG1Double.Standard.RISCV64.Image.addr, pc]
  refine { placed := placed
           poolValid := ?_
           codeValid := ?_
           stackPool := ?_
           stackCode := ?_
           readPool := ?_
           modulusMatches := ?_
           inverseMatches := ?_ }
  · intro op; rw [region]; exact code.poolValid op
  · intro r; rw [extent]; exact code.codeValid r
  · intro op; rw [stack, region]; exact code.stackPool op
  · intro r; rw [stack, extent]; exact code.stackCode r
  · intro op i aligned fits
    rw [region, newMem]
    apply run.keeps_access
    rw [← oldMem]
    exact code.readPool op i aligned (by simpa only [region] using fits)
  · intro op
    rw [region, newMem]
    have value := stable_words_preserved s t _ (code.poolValid op) (poolApart op) frame
      (by cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide)
    rw [value, ← oldMem]
    exact code.modulusMatches op
  · rw [region, newMem]
    have value := stable_word_preserved s t _ (code.poolValid .mul) (poolApart .mul) frame 48
      (by change 48 + 8 ≤ 56; decide)
    rw [value, ← oldMem]
    exact code.inverseMatches


theorem add_code_preserved (entry s t old new : CPU) {events}
    (run : Replay (imagesAt entry) s events t)
    (oldMem : old.mem = s.mem) (newMem : new.mem = t.mem)
    (stack : activeStack new = activeStack old)
    (pc : new.pc = old.pc)
    (frame : ∀ p, ¬(layoutAt s).area.Contains p → t.mem.cells p = s.mem.cells p)
    (poolApart : ∀ op, (layoutAt s).area.Disjoint (Crypto.BlsG1Add.Standard.RISCV64.poolRegion old op))
    (oneApart : (layoutAt s).area.Disjoint (Crypto.BlsG1Add.Standard.RISCV64.oneRegion old))
    (placed : Crypto.BlsG1Add.Standard.RISCV64.Placed new new)
    (code : AddCode old) : AddCode new := by
  have region (op) : Crypto.BlsG1Add.Standard.RISCV64.poolRegion new op =
      Crypto.BlsG1Add.Standard.RISCV64.poolRegion old op := by
    cases op <;> simp only [Crypto.BlsG1Add.Standard.RISCV64.poolRegion, pc]
  have one : Crypto.BlsG1Add.Standard.RISCV64.oneRegion new =
      Crypto.BlsG1Add.Standard.RISCV64.oneRegion old := by
    simp only [Crypto.BlsG1Add.Standard.RISCV64.oneRegion, pc]
  have extent (r) : Crypto.BlsG1Add.Standard.RISCV64.extent new r =
      Crypto.BlsG1Add.Standard.RISCV64.extent old r := by
    cases r <;> simp only [Crypto.BlsG1Add.Standard.RISCV64.extent,
      Crypto.BlsG1Add.Standard.RISCV64.Image.addr, pc]
  refine { placed := placed
           poolValid := ?_
           oneValid := ?_
           codeValid := ?_
           stackPool := ?_
           stackOne := ?_
           stackCode := ?_
           readPool := ?_
           readOne := ?_
           oneMatches := ?_
           modulusMatches := ?_
           inverseMatches := ?_ }
  · intro op; rw [region]; exact code.poolValid op
  · rw [one]; exact code.oneValid
  · intro r; rw [extent]; exact code.codeValid r
  · intro op; rw [stack, region]; exact code.stackPool op
  · rw [stack, one]; exact code.stackOne
  · intro r; rw [stack, extent]; exact code.stackCode r
  · intro op i aligned fits
    rw [region, newMem]
    apply run.keeps_access
    rw [← oldMem]
    exact code.readPool op i aligned (by simpa only [region] using fits)
  · intro i aligned fits
    rw [one, newMem]
    apply run.keeps_access
    rw [← oldMem]
    exact code.readOne i aligned (by simpa only [one] using fits)
  · rw [one, newMem]
    have value := stable_words_preserved s t _ code.oneValid oneApart frame (by change 48 ≤ 48; decide)
    rw [value, ← oldMem]
    exact code.oneMatches
  · intro op
    rw [region, newMem]
    have value := stable_words_preserved s t _ (code.poolValid op) (poolApart op) frame
      (by cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide)
    rw [value, ← oldMem]
    exact code.modulusMatches op
  · rw [region, newMem]
    have value := stable_word_preserved s t _ (code.poolValid .mul) (poolApart .mul) frame 48
      (by change 48 + 8 ≤ 56; decide)
    rw [value, ← oldMem]
    exact code.inverseMatches


end Crypto.BlsSkToPk.RISCV64
