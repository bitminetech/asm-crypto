import Proofs.BlsFp6MulVStandard.X86Path
import Proofs.BlsFp6MulVStandard.EthLibAdapter

namespace Crypto.BlsFp6MulVStandard.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.BlsFp6Neg (readFp2 readFp6 fp2Region fullRegion fp2_bytes_agree)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp2MulNrStandard.X86_64 (coefficientValues resultWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6MulV (rotation_reads)

set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
attribute [local irreducible] afterChild afterCopy complete childCall child

private theorem same_words (s : Cpu) (p : Val) : memoryWords s p = readWords (byteView s.mem) p := by
  simp only [memoryWords, readWords, byteView_read64]

private theorem coordinates (s : Cpu) (p : Val) :
    coefficientValues s (fp2Region p) = (readFp2 (byteView s.mem) p).values := by
  unfold coefficientValues readFp2 Crypto.BlsFp2Add.Coefficients.values
  simp [Crypto.BlsFp2MulNrStandard.X86_64.lane, Crypto.BlsFp2MulNrStandard.X86_64.offset,
    Crypto.HMACSHA256.regionSlice, fp2Region, same_words]

private theorem bytes (s : Cpu) (p : Val) :
    resultWords s (fp2Region p) = (readFp2 (byteView s.mem) p).bytes := by
  unfold resultWords readFp2 Crypto.BlsFp2Add.Coefficients.bytes
  simp [Crypto.BlsFp2MulNrStandard.X86_64.lane, Crypto.BlsFp2MulNrStandard.X86_64.offset,
    Crypto.HMACSHA256.regionSlice, fp2Region, same_words]

private theorem child_cpu (sha : Bool) (s : Cpu) (a : Crypto.Baseline.Authority) (i : AuthorityInputs sha s a) :
    (childCall sha s a i).cpu = child sha s := by
  rw [childCall]
  rfl

private theorem child_value {sha : Bool} {base : Val} (c : Call sha base) (r : Trace) (route : Route c r) :
    (readFp2 (byteView (afterChild sha c.cpu).mem) (temporary c.cpu)).values =
      Crypto.BlsFp2MulNr.reference (readFp6 (byteView c.cpu.mem) (input c.cpu)).c2.bytes := by
  let s := c.cpu
  have p := prepared s c.boundary.live
  have received := route.arithmetic.value
  rw [child_cpu, child_out sha s p, scratch_region, coordinates] at received
  have src : Crypto.BlsFp2MulNrStandard.X86_64.left (child sha s) = fp2Region (input s + 192#64) :=
    child_input sha s p
  rw [src, bytes] at received
  have words := child_inputs sha s c.boundary.stackValid c.boundary.inputValid c.boundary.stackInput p
  rw [src] at words
  change readFp2 (byteView (child sha s).mem) (input s + 192#64) = _ at words
  rw [words, Crypto.BlsFp2MulNrStandard.ethlib_agreement] at received
  · exact received
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using c.boundary.canonicalInput.2.2.1
  · simpa only [Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words] using c.boundary.canonicalInput.2.2.2

private theorem kept_input {sha : Bool} {base : Val} (c : Call sha base) (r : Trace) (route : Route c r)
    (off : Nat) (fits : off + 96 ≤ 288) :
    readFp2 (byteView (afterChild sha c.cpu).mem) (input c.cpu + BitVec.ofNat 64 off) =
      readFp2 (byteView c.cpu.mem) (input c.cpu + BitVec.ofNat 64 off) := by
  let s := c.cpu
  have b := c.boundary
  have p := prepared s b.live
  apply fp2_bytes_agree _ _ (slice_valid (fullRegion (input s)) off 96 b.inputValid fits (by decide))
  intro q h
  have away : ¬ (stack s).Contains q := fun hit => b.stackInput q ⟨hit,
    slice_inside _ off 96 b.inputValid fits (by decide) _ h⟩
  have kept := route.child.outside q
    (fun h => away (slice_inside _ 0 32 b.stackValid (by change 0+32 ≤ 192; decide) (by decide) _ h))
    (fun h => away (slice_inside _ 40 96 b.stackValid (by change 40+96 ≤ 192; decide) (by decide) _ h))
  exact (congrArg (fun byte => some (none,byte)) kept).trans (before_child_outside sha s b.stackValid p q away)

theorem serial_values {sha : Bool} {base : Val} (c : Call sha base) (r : Trace) (route : Route c r) :
    (readFp6 (byteView (complete (afterChild sha c.cpu)).mem) (output c.cpu)).values =
      ethlibReference (readFp6 (byteView c.cpu.mem) (input c.cpu)).bytes := by
  let s := c.cpu
  let b := c.boundary
  have rotated := route.rotation.memory
  have valid : (fp2Region (temporary s)).Valid := by
    rw [← scratch_region]
    exact slice_valid _ 40 96 b.stackValid (by change 40+96 ≤ 192; decide) (by decide)
  have apart : (fullRegion (output s)).Disjoint (fp2Region (temporary s)) := by
    rw [← scratch_region]
    exact fun q ⟨out, held⟩ => b.stackOutput q
      ⟨slice_inside _ 40 96 b.stackValid (by change 40+96 ≤ 192; decide) (by decide) _ held, out⟩
  rw [route.abi.memory, rotated, rotation_reads _ _ _ _ b.outputValid b.inputValid valid apart (.inr b.separate)]
  have lo := kept_input c r route 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at lo
  rw [lo, kept_input c r route 96 (by decide), ethlib_agreement _ b.canonicalInput]
  change ((readFp2 _ _).values, (readFp2 _ _).values, (readFp2 _ _).values) =
    Crypto.BlsFp6MulV.reference (readFp6 _ _).bytes
  rw [child_value c r route]
  simp only [Crypto.BlsFp6MulV.reference, Crypto.BlsFp6MulV.representative, readFp6,
    Crypto.BlsFp6Neg.gatherFp6, Crypto.BlsFp6Neg.coefficientRegion, Crypto.BlsFp6Neg.coefficientOffset,
    Crypto.BlsFp6Neg.Coefficients.bytes, Crypto.BlsFp2Add.Coefficients.bytes,
    Crypto.BlsFp2Add.Coefficients.values, Crypto.BlsFpNeg.ofLE_words]
  rw [show BitVec.ofNat 64 (96 * (0 : Fin 3).val) = 0#64 from rfl, BitVec.add_zero]
  rfl

#print axioms serial_values

end Crypto.BlsFp6MulVStandard.X86_64
