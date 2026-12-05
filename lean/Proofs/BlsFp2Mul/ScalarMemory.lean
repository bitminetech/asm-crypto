import Proofs.BlsFp2Mul.ScalarPlan
import Proofs.BlsFp12Conjugate.RegionSlice
import Proofs.BlsFp12Conjugate.Fp6Memory

namespace Crypto.BlsFp2Mul

open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

def fieldRegion (p : Word) : Region := ⟨p, 48⟩
def pairRegion (p : Word) : Region := ⟨p, 96⟩
def temporaryRegion (p : Word) : Region := ⟨p, 192⟩

theorem read_field_agree {m n : Arm64.Memory} (base : Word) (valid : (fieldRegion base).Valid)
    (same : ∀ p, (fieldRegion base).Contains p → m.cells p = n.cells p) :
    readWords m base = readWords n base := by
  have word (i : Fin 6) : m.read64 (base + BitVec.ofNat 64 (8*i.val)) =
      n.read64 (base + BitVec.ofNat 64 (8*i.val)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact same _ (caller_region_contains_offset _ valid _ (by
      change 8*i.val + j.val < 48; have := i.isLt; have := j.isLt; omega))
  have zero : m.read64 base = n.read64 base := by
    have sameWidth : m.read64 (base + 0#64) = n.read64 (base + 0#64) := word 0
    simpa only [BitVec.add_zero] using sameWidth
  simp only [readWords, Words.mk.injEq]
  exact ⟨zero, word 1, word 2, word 3, word 4, word 5⟩

theorem read_field_written (m : Arm64.Memory) (base : Word) (words : Words) :
    readWords (writeWords m base words) base = words := by
  have limb (i : Fin 6) :
      (writeWords m base words).read64 (base + BitVec.ofNat 64 (8*i.val)) = nthWord words i.val :=
    writeWords_word _ _ _ _ _ i.isLt (by decide)
  have zero := limb 0
  simp only [BitVec.add_zero] at zero
  cases words
  simp [readWords, nthWord] at zero ⊢
  exact ⟨zero, limb 1, limb 2, limb 3, limb 4, limb 5⟩

theorem coefficient_write_outside (m : Arm64.Memory) (base : Word) (word : Words) (valid : (fieldRegion base).Valid)
    (p : Word) (outside : ¬(fieldRegion base).Contains p) :
    (writeWords m base word).cells p = m.cells p :=
  writeWords_outside _ _ _ _ _ (caller_outside_delta _ valid p outside)

structure FieldWrite (start out : Arm64.Memory) (p : Word) (w : Words) : Prop where
  result : readWords out p = w
  outside : ∀ q, ¬ (fieldRegion p).Contains q → out.cells q = start.cells q

theorem FieldWrite.of_store (m : Arm64.Memory) (p : Word) (w : Words) (valid : (fieldRegion p).Valid) :
    FieldWrite m (writeWords m p w) p w :=
  ⟨read_field_written _ _ _, fun q outside => coefficient_write_outside m p w valid q outside⟩

theorem FieldWrite.read_other {start out : Arm64.Memory} {p q : Word} {w : Words}
    (effect : FieldWrite start out p w) (valid : (fieldRegion q).Valid)
    (apart : (fieldRegion p).Disjoint (fieldRegion q)) :
    readWords out q = readWords start q :=
  read_field_agree q valid (fun addr inside => effect.outside addr (fun hit => apart addr ⟨hit, inside⟩))

theorem written_twice (m : Arm64.Memory) (p : Word) (temporary w : Words) (valid : (fieldRegion p).Valid) :
    FieldWrite m (writeWords (writeWords m p temporary) p w) p w :=
  ⟨read_field_written _ _ _, fun q outside => (coefficient_write_outside _ _ _ valid q outside).trans
    (coefficient_write_outside _ _ _ valid q outside)⟩

end Crypto.BlsFp2Mul
