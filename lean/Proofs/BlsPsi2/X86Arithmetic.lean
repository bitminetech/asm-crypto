import Proofs.BlsPsi2.X86Coordinate

namespace Crypto.BlsPsi2.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)

attribute [local irreducible] affineCPU scaleCPU scaledCPU in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem scale_value {base : Val} {c : Invocation base} {a : Cpu} {r : AffineResult (affineCall c) a}
    {events : List Event} {route} (o : Outer c a r events route) :
    readCoordinate (byteView (scaledCPU base a).mem) (temporary (pointArea c.cpu).base).base =
      scale (Crypto.BlsG2Affine.reference (originalPoint c.cpu)).1 := by
  let ready := scaleCPU base a
  let scalarAddr := (scalarArea base).base
  let xAddr := (scratch c.cpu).base
  let dst := (temporary (pointArea c.cpu).base).base
  have inputEq : readFp2 (byteView ready.mem) xAddr = readFp2 (byteView a.mem) xAddr := by
    have shape : affineArea (scratch c.cpu).base 0 = Crypto.BlsFp6Neg.fp2Region xAddr := by
      change (⟨(scratch c.cpu).base+0#64,96⟩ : Region) = _
      rw [BitVec.add_zero]
      rfl
    apply fp2_bytes_agree _ _ (shape ▸ (scale_windows c).leftValid)
    intro p h
    have inScratch := (scale_windows c).sourceInside p (shape.symm ▸ h)
    exact congrArg (fun w => some (none,w)) (o.scaleEntry.outside p (fun slot => scratch_callSlot c p ⟨slot,inScratch⟩))
  have scalarEq : (readWords (byteView ready.mem) scalarAddr).value = scalar := (scale_values r o.scaleEntry).scalar
  have childAddr : (Crypto.BlsG2Affine.X86_64.layout (affineCall c).cpu).outputBase = xAddr := (affine_entry c).output
  have first := congrArg Prod.fst r.value
  change ((Crypto.BlsFpMul.X86_64.readLimbs a.mem
    ((Crypto.BlsG2Affine.X86_64.layout (affineCall c).cpu).outputBase+0#64)).value,
    (Crypto.BlsFpMul.X86_64.readLimbs a.mem
    ((Crypto.BlsG2Affine.X86_64.layout (affineCall c).cpu).outputBase+0#64+48#64)).value) = _ at first
  rw [childAddr,BitVec.add_zero,limbs_view,limbs_view,affine_input_original c] at first
  change (readFp2 (byteView a.mem) xAddr).values = _ at first
  have v := o.scaled.value
  change readCoordinate (byteView (scaledCPU base a).mem) (ready.regs.get .rdi) =
    Crypto.BlsFp2MulFp.reference (readFp2 (byteView ready.mem) (ready.regs.get .rsi)).bytes
      (readWords (byteView ready.mem) (ready.regs.get .rdx)).bytes at v
  rw [o.scaleEntry.destination,o.scaleEntry.source,o.scaleEntry.scalar] at v
  change readCoordinate _ dst = Crypto.BlsFp2MulFp.reference (readFp2 (byteView ready.mem) xAddr).bytes
    (readWords (byteView ready.mem) scalarAddr).bytes at v
  rw [inputEq] at v
  unfold Crypto.BlsFp2MulFp.reference at v
  simp only [Coefficients.bytes,ofLE_words,scalarEq] at v
  unfold scale
  rw [← first]
  exact v

attribute [local irreducible] scaleCPU scaledCPU selectedCPU negInput in
theorem neg_source_agree {base : Val} {c : Invocation base} {a : Cpu} {r : AffineResult (affineCall c) a}
    {events : List Event} {route} (o : Outer c a r events route) :
    readFp2 (byteView (negInput base (scaledCPU base a)).mem) (affineArea (scratch c.cpu).base 1).base =
      readFp2 (byteView a.mem) (affineArea (scratch c.cpu).base 1).base := by
  apply fp2_bytes_agree _ _ (neg_source_valid c)
  intro p h
  have xy := neg_source_inside c p h
  have slot : ¬(callSlot c.cpu).Contains p := fun hit => scratch_callSlot c p ⟨hit,xy⟩
  have noPoint : ¬(pointArea c.cpu).Contains p := fun hit => c.pointStack p ⟨hit,scratch_inside c p xy⟩
  have dst : ¬(selectedDst c.cpu false).Contains p := fun hit => noPoint (coordinate_inside c.pointValid 0 p hit)
  have child : ¬(scaleFrame c.cpu).Contains p := fun hit => scaleFrame_scratch c p ⟨hit,xy⟩
  have temp : ¬(temporary (pointArea c.cpu).base).Contains p := fun hit => noPoint (coordinate_inside c.pointValid 2 p hit)
  let lift := fun w : BitVec 8 => (Arm64.Memory.ofFn (fun _ => w)).cells p
  exact (congrArg lift (o.negEntry.outside p slot)).trans ((selected_keeps o.chooseX p dst).trans
    (congrArg lift ((scale_outside r o.scale p child temp).trans (o.scaleEntry.outside p slot))))

private theorem neg_reference (a : Coefficients) (valid : a.canonical) :
    Crypto.BlsFp2Neg.reference a.bytes = negate a.values := by
  unfold Crypto.BlsFp2Neg.reference negate
  exact Prod.ext
    (by simpa only [Coefficients.bytes,ofLE_words,coefficientNeg] using
      (Crypto.BlsFpNeg.neg_mask_eq_reference a.c0.bytes
        (by simpa only [Crypto.BlsFpNeg.Valid,ofLE_words] using valid.1)).symm)
    (by simpa only [Coefficients.bytes,ofLE_words,coefficientNeg] using
      (Crypto.BlsFpNeg.neg_mask_eq_reference a.c1.bytes
        (by simpa only [Crypto.BlsFpNeg.Valid,ofLE_words] using valid.2)).symm)

private theorem neg_read (s : Cpu) (p : Val) :
    Crypto.BlsFp2Neg.X86_64.readCoefficients s p = readFp2 (byteView s.mem) p := by
  unfold Crypto.BlsFp2Neg.X86_64.readCoefficients
  rw [Crypto.BlsFp2Neg.X86_64.mem_layout,Crypto.BlsFp2Neg.X86_64.mem_layout]
  rfl

attribute [local irreducible] affineCPU scaleCPU scaledCPU selectedCPU negInput negOutput in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
theorem negated_value {base : Val} {c : Invocation base} {a : Cpu} {r : AffineResult (affineCall c) a}
    {events : List Event} {route} (o : Outer c a r events route) :
    readCoordinate (byteView (negOutput base (scaledCPU base a)).mem) (temporary (pointArea c.cpu).base).base =
      negate (Crypto.BlsG2Affine.reference (originalPoint c.cpu)).2 := by
  let input := negInput base (scaledCPU base a)
  let yAddr := (affineArea (scratch c.cpu).base 1).base
  have v := o.neg.value
  rw [neg_read,neg_read] at v
  have had : (Crypto.BlsFp2Neg.X86_64.left input).base = yAddr := o.negEntry.src
  have can : (Crypto.BlsFp2Neg.X86_64.readCoefficients input (Crypto.BlsFp2Neg.X86_64.left input).base).canonical := by
    dsimp only [input]
    rw [negInput]
    exact (neg_values r o.scale o.scaled).source
  rw [neg_read,had] at can
  rw [neg_reference _ can,neg_source_agree o] at v
  have y := congrArg Prod.snd r.value
  have loc : (Crypto.BlsG2Affine.X86_64.layout (affineCall c).cpu).outputBase = (scratch c.cpu).base :=
    (affine_entry c).output
  change ((Crypto.BlsFpMul.X86_64.readLimbs a.mem
    ((Crypto.BlsG2Affine.X86_64.layout (affineCall c).cpu).outputBase+96#64)).value,
    (Crypto.BlsFpMul.X86_64.readLimbs a.mem
    ((Crypto.BlsG2Affine.X86_64.layout (affineCall c).cpu).outputBase+96#64+48#64)).value) = _ at y
  rw [loc,limbs_view,limbs_view,affine_input_original c] at y
  change readCoordinate (byteView a.mem) yAddr = _ at y
  rw [← y]
  exact v

end Crypto.BlsPsi2.X86_64
