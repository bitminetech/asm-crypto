import Proofs.BlsFp6MulV.Limbs
import Proofs.BlsFp12Conjugate.RegionSlice

namespace Crypto.BlsFp6MulV

open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (Coefficients fullRegion readFp2 readFp6 fp2Region fp2_bytes_agree)
open Crypto.BlsFp12Conjugate (Word copyWords copiedRegion copied_outside copied_word
  slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read)

def middleFromHigh (m : Arm64.Memory) (out src : Word) :=
  copyWords m (out + 192#64) (src + 96#64) 12

def lowToMiddle (m : Arm64.Memory) (out src : Word) :=
  copyWords (middleFromHigh m out src) (out + 96#64) src 12

def copyRotation (m : Arm64.Memory) (out src tmp : Word) :=
  copyWords (lowToMiddle m out src) out tmp 12

private theorem read_limb (m : Arm64.Memory) (base : Word) (i : Fin 6) :
    nthWord (readWords m base) i.val = m.read64 (base + BitVec.ofNat 64 (8 * i.val)) := by
  fin_cases i
  · exact (congrArg m.read64 (BitVec.add_zero base)).symm
  all_goals rfl

theorem copied_fp2 (m : Arm64.Memory) (dst src : Word) :
    readFp2 (copyWords m dst src 12) dst = readFp2 m src := by
  have lane (off : Nat) (fits : off + 6 ≤ 12) :
      readWords (copyWords m dst src 12) (dst + BitVec.ofNat 64 (8 * off)) =
        readWords m (src + BitVec.ofNat 64 (8 * off)) := by
    apply words_from_read
    intro i
    simp only [read_limb, BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
    exact copied_word _ _ _ _ _ (by have := i.isLt; omega) (by decide)
  have low := lane 0 (by decide)
  have high := lane 6 (by decide)
  unfold readFp2
  exact congrArg₂ Crypto.BlsFp2Add.Coefficients.mk (by simpa using low) high

theorem copy_preserves_fp2 (m : Arm64.Memory) {out src kept : Word}
    (fit : (fp2Region out).Valid) (fitKept : (fp2Region kept).Valid)
    (apart : (fp2Region out).Disjoint (fp2Region kept)) :
    readFp2 (copyWords m out src 12) kept = readFp2 m kept := by
  apply fp2_bytes_agree _ _ fitKept
  intro p inside
  exact copied_outside m out src 12 fit p (fun hit => apart p ⟨hit, inside⟩)

private theorem region_fit (base : Word) (valid : (fullRegion base).Valid) (n : Nat) (fit : n + 96 ≤ 288) :
    (fp2Region (base + BitVec.ofNat 64 n)).Valid :=
  slice_valid (fullRegion base) n 96 valid fit (by decide)

private theorem slice_apart (base : Word) (valid : (fullRegion base).Valid)
    (early late : Nat) (order : early + 96 ≤ late) (fit : late + 96 ≤ 288) :
    (fp2Region (base + BitVec.ofNat 64 early)).Disjoint (fp2Region (base + BitVec.ofNat 64 late)) :=
  slices_disjoint (fullRegion base) early 96 late 96 valid order fit (by decide) (by decide)

theorem rotation_reads (m : Arm64.Memory) (out src tmp : Word)
    (dst : (fullRegion out).Valid) (source : (fullRegion src).Valid)
    (scratch : (fp2Region tmp).Valid) (external : (fullRegion out).Disjoint (fp2Region tmp))
    (shares : out = src ∨ (fullRegion out).Disjoint (fullRegion src)) :
    readFp6 (copyRotation m out src tmp) out =
      ⟨readFp2 m tmp, readFp2 m src, readFp2 m (src + 96#64)⟩ := by
  have o₀ : (fp2Region out).Valid := by simpa using region_fit out dst 0 (by decide)
  have o₁ : (fp2Region (out + 96#64)).Valid := region_fit out dst 96 (by decide)
  have o₂ : (fp2Region (out + 192#64)).Valid := region_fit out dst 192 (by decide)
  have i₀ : (fp2Region src).Valid := by simpa using region_fit src source 0 (by decide)
  have d₀₁ : (fp2Region out).Disjoint (fp2Region (out + 96#64)) := by
    simpa using slice_apart out dst 0 96 (by decide) (by decide)
  have d₀₂ : (fp2Region out).Disjoint (fp2Region (out + 192#64)) := by
    simpa using slice_apart out dst 0 192 (by decide) (by decide)
  have d₁₂ : (fp2Region (out + 96#64)).Disjoint (fp2Region (out + 192#64)) :=
    slice_apart out dst 96 192 (by decide) (by decide)
  have separate (off : Nat) (inBounds : off + 96 ≤ 288) :
      (fp2Region (out + BitVec.ofNat 64 off)).Disjoint (fp2Region tmp) :=
    fun p h => external p ⟨slice_inside (fullRegion out) off 96 dst inBounds (by decide) p h.1, h.2⟩
  have keep : (fp2Region (out + 192#64)).Disjoint (fp2Region src) := by
    rcases shares with rfl | apart
    · exact fun p h => d₀₂ p ⟨h.2,h.1⟩
    · intro p h
      have second : (slice (fullRegion src) 0 96).Contains p := by
        simpa [slice, fullRegion, fp2Region, copiedRegion] using h.2
      exact apart p ⟨slice_inside (fullRegion out) 192 96 dst (by change 192+96 ≤ 288; decide) (by decide) p h.1,
        slice_inside (fullRegion src) 0 96 source (by change 0+96 ≤ 288; decide) (by decide) p second⟩
  have low : readFp2 (copyRotation m out src tmp) out = readFp2 m tmp :=
    (copied_fp2 _ _ _).trans ((copy_preserves_fp2 _ o₁ scratch (separate 96 (by decide))).trans
      (copy_preserves_fp2 _ o₂ scratch (separate 192 (by decide))))
  have middle : readFp2 (copyRotation m out src tmp) (out + 96#64) = readFp2 m src :=
    (copy_preserves_fp2 _ o₀ o₁ d₀₁).trans ((copied_fp2 _ _ _).trans (copy_preserves_fp2 _ o₂ i₀ keep))
  have high : readFp2 (copyRotation m out src tmp) (out + 192#64) = readFp2 m (src + 96#64) :=
    (copy_preserves_fp2 _ o₀ o₂ d₀₂).trans ((copy_preserves_fp2 _ o₁ o₂ d₁₂).trans (copied_fp2 _ _ _))
  change Coefficients.mk (readFp2 (copyRotation m out src tmp) (out + 0#64))
    (readFp2 (copyRotation m out src tmp) (out + 96#64)) (readFp2 (copyRotation m out src tmp) (out + 192#64)) = _
  rw [BitVec.add_zero, low, middle, high]

theorem rotation_outside (m : Arm64.Memory) (out src tmp addr : Word)
    (valid : (fullRegion out).Valid) (outside : ¬(fullRegion out).Contains addr) :
    (copyRotation m out src tmp).cells addr = m.cells addr := by
  have keeps (mem : Arm64.Memory) (source : Word) (off : Nat) (size : off + 96 ≤ 288) :
      (copyWords mem (out + BitVec.ofNat 64 off) source 12).cells addr = mem.cells addr :=
    copied_outside mem _ source 12 (region_fit out valid off size) addr
      (fun h => outside (slice_inside _ off 96 valid size (by decide) addr h))
  have low := keeps (lowToMiddle m out src) tmp 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at low
  exact low.trans ((keeps (middleFromHigh m out src) src 96 (by decide)).trans
    (keeps m (src + 96#64) 192 (by decide)))

end Crypto.BlsFp6MulV
