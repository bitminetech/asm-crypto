import Proofs.BlsFp6Mul.ARMContext
import Proofs.BlsFp2Mul.ScalarLayout

namespace Crypto.BlsFp6Mul.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpNeg.ARM64 (writeWords)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside slices_disjoint)

def storePair (m : Arm64.Memory) (dst : Word) (x : Coefficients) :=
  writeWords (writeWords m dst x.c0) (dst + 48#64) x.c1

theorem pair_stored (m : Arm64.Memory) (dst : Word) (x : Coefficients)
    (valid : (fp2Region dst).Valid) : readFp2 (storePair m dst x) dst = x := by
  have low : (fieldRegion dst).Valid := by
    simpa only [Crypto.BlsFp12Conjugate.slice, fp2Region, fieldRegion, BitVec.add_zero] using
      slice_valid (fp2Region dst) 0 48 valid (by change _ ≤ 96; decide) (by decide)
  have high : (fieldRegion (dst + 48#64)).Valid :=
    slice_valid (fp2Region dst) 48 48 valid (by change _ ≤ 96; decide) (by decide)
  have apart : (fieldRegion dst).Disjoint (fieldRegion (dst + 48#64)) := by
    simpa only [Crypto.BlsFp12Conjugate.slice, fp2Region, fieldRegion, BitVec.add_zero] using
      slices_disjoint (fp2Region dst) 0 48 48 48 valid (by decide) (by change _ ≤ 96; decide) (by decide) (by decide)
  have a := FieldWrite.of_store m dst x.c0 low
  have b := FieldWrite.of_store (writeWords m dst x.c0) (dst + 48#64) x.c1 high
  have first := (b.read_other low (fun p both => apart p both.symm)).trans a.result
  exact congrArg₂ Coefficients.mk first b.result

theorem pair_outside (m : Arm64.Memory) (dst : Word) (x : Coefficients)
    (valid : (fp2Region dst).Valid) (p : Word) (outside : ¬ (fp2Region dst).Contains p) :
    (storePair m dst x).cells p = m.cells p := by
  have low : (fieldRegion dst).Valid := by
    simpa only [Crypto.BlsFp12Conjugate.slice, fp2Region, fieldRegion, BitVec.add_zero] using
      slice_valid (fp2Region dst) 0 48 valid (by change _ ≤ 96; decide) (by decide)
  have high : (fieldRegion (dst + 48#64)).Valid :=
    slice_valid (fp2Region dst) 48 48 valid (by change _ ≤ 96; decide) (by decide)
  have a := FieldWrite.of_store m dst x.c0 low
  have b := FieldWrite.of_store (writeWords m dst x.c0) (dst + 48#64) x.c1 high
  refine (b.outside p (fun hit => outside (slice_inside (fp2Region dst) 48 48 valid
    (by change _ ≤ 96; decide) (by decide) p hit))).trans (a.outside p ?_)
  intro hit
  apply outside
  apply slice_inside (fp2Region dst) 0 48 valid (by change _ ≤ 96; decide) (by decide) p
  simpa only [Crypto.BlsFp12Conjugate.slice, fp2Region, fieldRegion, BitVec.add_zero] using hit

end Crypto.BlsFp6Mul.ARM64
