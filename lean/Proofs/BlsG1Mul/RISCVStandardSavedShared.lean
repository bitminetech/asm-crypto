import Proofs.BlsG1Mul.RISCVStandardCaptureMemory
import Proofs.BlsG1Mul.RISCVStandardSharedFrame

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem saved_word_preserved (s t : CPU) (r : Region)
    (valid : r.Valid) (apart : (savedArea s).Disjoint r)
    (frame : ∀ p, ¬(savedArea s).Contains p → t.mem.cells p = s.mem.cells p)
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

theorem saved_words_preserved (s t : CPU) (r : Region)
    (valid : r.Valid) (apart : (savedArea s).Disjoint r)
    (frame : ∀ p, ¬(savedArea s).Contains p → t.mem.cells p = s.mem.cells p)
    (size : 48 ≤ r.bytes) : readWords t.mem r.base = readWords s.mem r.base := by
  have h0 := saved_word_preserved s t r valid apart frame 0 (by omega)
  have h1 := saved_word_preserved s t r valid apart frame 8 (by omega)
  have h2 := saved_word_preserved s t r valid apart frame 16 (by omega)
  have h3 := saved_word_preserved s t r valid apart frame 24 (by omega)
  have h4 := saved_word_preserved s t r valid apart frame 32 (by omega)
  have h5 := saved_word_preserved s t r valid apart frame 40 (by omega)
  simp [readWords] at h0 ⊢
  rw [h0, h1, h2, h3, h4, h5]
  simp

#print axioms saved_words_preserved
end Crypto.BlsG1Mul.Standard.RISCV64
