import Proofs.BlsFp12Conjugate.Halves
import Proofs.BlsFp6Neg.ARMEqual

namespace Crypto.BlsFp12Conjugate

open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (fullRegion laneRegion lane_valid lane_in_full)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

abbrev readFp6 := Crypto.BlsFp6Neg.ARM64.readCoefficients

private theorem lane_word_offset (base : Word) (lane limb : Fin 6) :
    (laneRegion base lane).base + BitVec.ofNat 64 (8 * limb.val) =
      base + BitVec.ofNat 64 (8 * (6 * lane.val + limb.val)) := by
  change base + BitVec.ofNat 64 (48 * lane.val) + BitVec.ofNat 64 (8 * limb.val) = _
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2
  omega

set_option maxRecDepth 10000 in
theorem readFp6_agree (m n : Arm64.Memory) (base : Word) (valid : (fullRegion base).Valid)
    (same : ∀ p, (fullRegion base).Contains p → m.cells p = n.cells p) :
    readFp6 m base = readFp6 n base := by
  unfold readFp6 Crypto.BlsFp6Neg.ARM64.readCoefficients
  apply congrArg Crypto.BlsFp6Neg.ARM64.collect
  funext i
  apply words_from_read
  intro j
  have read : m.read64 ((laneRegion base i).base + BitVec.ofNat 64 (8 * j.val)) =
      n.read64 ((laneRegion base i).base + BitVec.ofNat 64 (8 * j.val)) := by
    apply read64_eq_of_cells
    intro k
    apply same
    apply lane_in_full valid i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_region_contains_offset _ (lane_valid _ valid i)
    change 8 * j.val + k.val < 48
    have := j.isLt
    have := k.isLt
    omega
  rw [read]
  fin_cases j <;> simp [readWords, nthWord, BitVec.add_zero]

set_option maxRecDepth 10000 in
theorem copied_fp6 (m : Arm64.Memory) (dst src : Word) :
    readFp6 (copyWords m dst src 36) dst = readFp6 m src := by
  unfold readFp6 Crypto.BlsFp6Neg.ARM64.readCoefficients
  apply congrArg Crypto.BlsFp6Neg.ARM64.collect
  funext i
  apply words_from_read
  intro j
  have word := copied_word m dst src 36 (6 * i.val + j.val) (by have := i.isLt; have := j.isLt; omega)
    (by decide)
  rw [← lane_word_offset dst i j, ← lane_word_offset src i j] at word
  rw [word]
  fin_cases j <;> simp [readWords, nthWord, BitVec.add_zero]

set_option maxRecDepth 10000 in
theorem readFp6_common (m : Arm64.Memory) (base : Word) :
    Crypto.BlsFp6Neg.readFp6 m base = readFp6 m base := by
  simp [readFp6, Crypto.BlsFp6Neg.readFp6, Crypto.BlsFp6Neg.readFp2, Crypto.BlsFp6Neg.gatherFp6,
    Crypto.BlsFp6Neg.ARM64.readCoefficients, Crypto.BlsFp6Neg.ARM64.collect,
    Crypto.BlsFp6Neg.coefficientRegion, Crypto.BlsFp6Neg.coefficientOffset, laneRegion, Crypto.BlsFp6Neg.ARM64.offset,
    BitVec.add_assoc]



theorem words_agree (m n : Arm64.Memory) {base : Word} (valid : (Region.mk base 48).Valid)
    (same : ∀ p, (Region.mk base 48).Contains p → m.cells p = n.cells p) :
    readWords m base = readWords n base := by
  apply words_from_read
  intro i
  have word : m.read64 (base + BitVec.ofNat 64 (8 * i.val)) =
      n.read64 (base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    apply same
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_region_contains_offset _ valid
    change 8 * i.val + j.val < 48
    have := i.isLt
    have := j.isLt
    omega
  rw [word]
  fin_cases i <;> simp [readWords, nthWord, BitVec.add_zero]

theorem canonical_lane (m : Arm64.Memory) (base : Word)
    (h : (readFp6 m base).canonical) (lane : Fin 6) :
    (readWords m (laneRegion base lane).base).value < Crypto.BlsFpNeg.modulus := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩, e, f⟩ := h
  fin_cases lane
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f

end Crypto.BlsFp12Conjugate
