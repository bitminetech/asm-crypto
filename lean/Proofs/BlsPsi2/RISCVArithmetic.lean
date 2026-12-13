import Proofs.BlsPsi2.RISCVCoordinate

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFp6MulV (representative)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFpPow.RISCV64 (ReadSame)

def originalPoint (s : CPU) := Crypto.BlsPsi2.readPoint s.mem (pointArea s).base

attribute [local irreducible] affineCPU in
theorem affine_input_original {base : Addr} (c : Invocation base) :
    Crypto.BlsG2Affine.RISCV64.inputPoint (affineCall c).cpu = originalPoint c.cpu := by
  have e := affine_entry c
  have held (p : Addr) (h : (pointArea c.cpu).Contains p) :
      (affineCPU c.cpu).mem.cells p = c.cpu.mem.cells p :=
    e.unchanged p (fun stack => c.pointStack p ⟨h,stack⟩)
  unfold Crypto.BlsG2Affine.RISCV64.inputPoint originalPoint
  change Crypto.BlsPsi2.readPoint (affineCPU c.cpu).mem ((affineCPU c.cpu).reg 10) = _
  rw [e.input]
  exact Crypto.BlsPsi2.ARM64.point_agree c.point.extent held

attribute [local irreducible] affineCPU scaleCPU in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 2000000 in
theorem scale_value {base : Addr} {c : Invocation base} {a u : CPU}
    (l : AffineResult (affineCall c) a) (o : Outer c a u) :
    readCoordinate u.mem (temporary (pointArea c.cpu).base).base =
      scale (Crypto.BlsG2Affine.reference (originalPoint c.cpu)).1 := by
  let field := (scalarArea base).base
  have text : ReadSame (scaleCPU a).mem c.cpu.mem (scalarArea base) :=
    fun p h => o.scaleEntry.ctx.constant p (.inl h)
  have ca := text.limbs c.scalarInput.extent (by change 48 ≤ 48; decide)
  have constant : (readWords (scaleCPU a).mem field).value = scalar := by
    exact (congrArg Crypto.BlsFpNeg.Words.value ca).trans c.scalarValue
  have x := congrArg Prod.fst l.value
  have dst : (Crypto.BlsG2Affine.RISCV64.layout (affineCall c).cpu).outputBase = (scratch c.cpu).base :=
    (affine_entry c).output
  change (Crypto.BlsFp2Mul.coeffs a.mem
    ((Crypto.BlsG2Affine.RISCV64.layout (affineCall c).cpu).outputBase + 0#64)).values = _ at x
  rw [dst,BitVec.add_zero,affine_input_original c] at x
  have v := o.scale.value
  change readCoordinate u.mem (temporary (pointArea c.cpu).base).base =
    Crypto.BlsFp2MulFp.reference (Crypto.BlsFp2Mul.coeffs (scaleCPU a).mem (scratch c.cpu).base).bytes
      (readWords (scaleCPU a).mem field).bytes at v
  unfold Crypto.BlsFp2MulFp.reference at v
  simp only [Crypto.BlsFp2Add.Coefficients.bytes,ofLE_words,constant] at v
  rw [o.scaleEntry.mem] at v
  rw [← x]
  exact v

attribute [local irreducible] affineCPU scaleCPU selectedCPU negInput in
theorem neg_source_agree {base : Addr} {c : Invocation base} {a u : CPU}
    (o : Outer c a u) :
    readFp2 (negInput u).mem (affineArea (scratch c.cpu).base 1).base =
      readFp2 a.mem (affineArea (scratch c.cpu).base 1).base := by
  rw [o.negEntry.mem]
  have shape : xyArea (scratch c.cpu).base = scratch c.cpu := by rw [scratch_shape]; rfl
  have affineFit : (xyArea (scratch c.cpu).base).Valid := shape.symm ▸ (scratch_window c).extent
  have fit := affine_valid affineFit 1
  have region : Crypto.BlsFp6Neg.fp2Region (affineArea (scratch c.cpu).base 1).base =
      affineArea (scratch c.cpu).base 1 := rfl
  apply fp2_bytes_agree _ _ (region.symm ▸ fit)
  intro p hp
  have scratchByte : (scratch c.cpu).Contains p := shape ▸ affine_inside affineFit 1 p (region ▸ hp)
  have outPoint : ¬(pointArea c.cpu).Contains p := fun h => c.pointStack p ⟨h,scratch_inside c p scratchByte⟩
  have keep := select_keeps o.chooseX p (fun h => outPoint (coordinate_inside c.point.extent 0 p h))
  exact keep.trans ((o.scale.unchanged p (fun h => outPoint ((scale_windows c).resultInside p h))
      (fun h => scale_frame_scratch c p ⟨h,scratchByte⟩)).trans
      (congrArg (fun m : Arm64.Memory => m.cells p) o.scaleEntry.mem))

private theorem neg_reference (a : Crypto.BlsFp2Add.Coefficients) (valid : a.canonical) :
    Crypto.BlsFp2Neg.reference a.bytes = negate a.values := by
  unfold Crypto.BlsFp2Neg.reference negate
  exact Prod.ext
    (by simpa only [Crypto.BlsFp2Add.Coefficients.bytes,ofLE_words,coefficientNeg] using
      (Crypto.BlsFpNeg.neg_mask_eq_reference a.c0.bytes
        (by simpa only [Crypto.BlsFpNeg.Valid,ofLE_words] using valid.1)).symm)
    (by simpa only [Crypto.BlsFp2Add.Coefficients.bytes,ofLE_words,coefficientNeg] using
      (Crypto.BlsFpNeg.neg_mask_eq_reference a.c1.bytes
        (by simpa only [Crypto.BlsFpNeg.Valid,ofLE_words] using valid.2)).symm)

attribute [local irreducible] affineCPU negInput negOutput in
theorem negated_value {base : Addr} {c : Invocation base} {a u : CPU}
    (l : AffineResult (affineCall c) a) (o : Outer c a u) :
    readCoordinate (negOutput u).mem (temporary (pointArea c.cpu).base).base =
      negate (Crypto.BlsG2Affine.reference (originalPoint c.cpu)).2 := by
  have y := congrArg Prod.snd l.value
  have loc : (Crypto.BlsG2Affine.RISCV64.layout (affineCall c).cpu).outputBase = (scratch c.cpu).base :=
    (affine_entry c).output
  change readCoordinate a.mem ((Crypto.BlsG2Affine.RISCV64.layout (affineCall c).cpu).outputBase+96#64) = _ at y
  rw [loc,affine_input_original c] at y
  have values := o.neg.value
  change readCoordinate (negOutput u).mem (temporary (pointArea c.cpu).base).base =
    Crypto.BlsFp2Neg.reference (readFp2 (negInput u).mem (affineArea (scratch c.cpu).base 1).base).bytes at values
  have canonical : (Crypto.BlsFp2NegStandard.RISCV64.readCoefficients (negInput u).mem
      (Crypto.BlsFp2NegStandard.RISCV64.left (negInput u)).base).canonical := by
    rw [negInput]
    exact neg_source_value l o.scaleEntry o.scale
  have address : (Crypto.BlsFp2NegStandard.RISCV64.left (negInput u)).base = (affineArea (scratch c.cpu).base 1).base :=
    o.negEntry.src
  change (readFp2 (negInput u).mem (Crypto.BlsFp2NegStandard.RISCV64.left (negInput u)).base).canonical at canonical
  rw [address] at canonical
  rw [neg_reference _ canonical,neg_source_agree o] at values
  change readCoordinate a.mem (affineArea (scratch c.cpu).base 1).base = _ at y
  rw [← y]
  exact values

end Crypto.BlsPsi2.RISCV64
