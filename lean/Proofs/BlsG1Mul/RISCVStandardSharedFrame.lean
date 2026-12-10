import Proofs.BlsG1Mul.RISCVStandardMemoryFrame
import Proofs.BlsG1Mul.RISCVStandardWorkspace

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

theorem shared_word_preserved (s t : CPU) (r : Region)
    (valid : r.Valid) (apart : (activeStack s).Disjoint r)
    (frame : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p)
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

theorem shared_words_preserved (s t : CPU) (r : Region)
    (valid : r.Valid) (apart : (activeStack s).Disjoint r)
    (frame : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p)
    (size : 48 ≤ r.bytes) : readWords t.mem r.base = readWords s.mem r.base := by
  have h0 := shared_word_preserved s t r valid apart frame 0 (by omega)
  have h1 := shared_word_preserved s t r valid apart frame 8 (by omega)
  have h2 := shared_word_preserved s t r valid apart frame 16 (by omega)
  have h3 := shared_word_preserved s t r valid apart frame 24 (by omega)
  have h4 := shared_word_preserved s t r valid apart frame 32 (by omega)
  have h5 := shared_word_preserved s t r valid apart frame 40 (by omega)
  simp [readWords] at h0 ⊢
  rw [h0, h1, h2, h3, h4, h5]
  simp

theorem shared_infinity_preserved (s t : CPU) (base : BitVec 64)
    (valid : (⟨base, 144⟩ : Region).Valid)
    (apart : (activeStack s).Disjoint ⟨base, 144⟩)
    (frame : ∀ p, ¬(activeStack s).Contains p → t.mem.cells p = s.mem.cells p)
    (literal : InfinityModelLoaded s.mem base) :
    InfinityModelLoaded t.mem base := by
  intro i
  rw [← literal i]
  apply read8_of_cell
  apply frame
  intro inside
  apply apart _ ⟨inside, ?_⟩
  exact caller_region_contains_offset _ valid _ i.isLt

#print axioms shared_words_preserved
#print axioms shared_infinity_preserved
end Crypto.BlsG1Mul.Standard.RISCV64
