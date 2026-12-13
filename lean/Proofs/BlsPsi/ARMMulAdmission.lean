import Proofs.BlsPsi.ARMMulEntry
import Proofs.BlsFp6Mul.ARMWordValue

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.ARM64 (packed_words packed_coefficients)
open Crypto.Kzg.FrMul (pack)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure MulValues (base : Address) (y : Bool) (s : State) : Prop where
  leftCanonical : reduced (BlsPsi2.readCoordinate s.mem (mulConstant base y).base)
  rightCanonical : reduced (BlsPsi2.readCoordinate s.mem (s.sp+192#64))
  modulus : pack (BlsFp2Mul.ARM64.readWords s.mem (BlsFp2MulStandard.ARM64.constants (multiplyAt base)).base 6)
    = BlsFpNeg.modulus
  inverse : s.mem.read64 ((BlsFp2MulStandard.ARM64.constants (multiplyAt base)).base+48#64)
    = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  squares : pack (BlsFp2Mul.ARM64.readWords s.mem (BlsFp2MulStandard.ARM64.squared (multiplyAt base)).base 12)
    = BlsFpNeg.modulus * BlsFpNeg.modulus

theorem mul_return {base : Address} {s : State} {y : Bool}
    (pc : s.pc = base+BitVec.ofNat 64 (mulArgsSite y)) :
    (mulEntered y s).readReg64 .lr = base+BitVec.ofNat 64 ((mulSite y).offset+4) := by
  unfold mulEntered
  rw [entered_return,(mul_arguments s y).1.pc,pc,BitVec.add_assoc,BitVec.add_assoc]
  cases y <;> rfl

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 17000 in
def mul_invocation {base : Address} (c : Invocation base) {s : State} {y : Bool} {past}
    (path : LinkedExecution (imageAt base) c.cpu past s)
    (pc : s.pc = base+BitVec.ofNat 64 (mulArgsSite y)) (live : s.status = .Running)
    (stack : s.sp = c.cpu.sp-384#64) (constant : s.readReg64 .x21 = (multipliersArea base).base)
    (values : MulValues base y s) : Mul.Invocation (multiplyAt base) := by
  let t := mulEntered y s
  have pointers : MulPointers y s t := mul_pointers y s
  have linked := path.append (mul_entered pc live (path.keeps_code (c.loaded .wrapper)))
  have dst : Mul.result t = resultCoordinate c.cpu y := by
    change (⟨t.readReg64 .x2,96⟩ : Region) = _
    rw [pointers.result,stack,mul_result_shape]
  have left : Mul.left t = mulConstant base y := by
    change (⟨t.readReg64 .x0,96⟩ : Region) = _
    rw [pointers.constant,constant,mul_constant_shape]
  have right : Mul.right t = mulTemporary c.cpu := by
    change (⟨t.readReg64 .x1,96⟩ : Region) = _
    rw [pointers.temporary,stack,mul_temp_shape]
  have work : Mul.stackRegion t = mulFrame c.cpu := by
    change (⟨t.sp-384#64,384⟩ : Region) = _
    rw [pointers.stack,stack,mul_frame_shape]
  have inside (p : Address) (h : (Mul.stackRegion t).Contains p) : (scope base c.cpu).exclusive p :=
    .inr (mul_frame_inside c (work ▸ h))
  have outInside (p : Address) (h : (Mul.result t).Contains p) : (scope base c.cpu).exclusive p :=
    .inr (scratch_inside c (mul_result_inside c y (dst ▸ h)))
  have constantInside (p : Address) (h : (Mul.left t).Contains p) : constantMember base p :=
    .inl (mul_const_inside c y (left ▸ h))
  have pool (p : Address) (h : (BlsFp2MulStandard.ARM64.constants (multiplyAt base)).Contains p) : constantMember base p :=
    .inr (.inr (.inr (.inl h)))
  have squares (p : Address) (h : (BlsFp2MulStandard.ARM64.squared (multiplyAt base)).Contains p) : constantMember base p :=
    .inr (.inr (.inr (.inr (.inl h))))
  have aligned : s.sp &&& 15#64 = 0#64 := by
    rw [stack]
    exact BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq c.alignedSP) (by decide)
  have stackNat : s.sp.toNat % 8 = 0 := by
    have fact := congrArg BitVec.toNat aligned
    rw [BitVec.toNat_and] at fact
    change s.sp.toNat &&& (2^4-1) = 0 at fact
    rw [Nat.and_two_pow_sub_one_eq_mod] at fact
    omega
  have addrAlign (p off : Address) (h : p.toNat % 8 = 0) (offset : off.toNat % 8 = 0) :
      (p+off).toNat % 8 = 0 := by
    rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,h,offset]
  have off8 : (coordinateOffset y).toNat % 8 = 0 := by cases y <;> decide
  have leftValue : reduced (Mul.values t.mem (Mul.left t).base) := by
    rw [packed_coefficients,left,pointers.mem]
    exact values.leftCanonical
  have rightValue : reduced (Mul.values t.mem (Mul.right t).base) := by
    rw [packed_coefficients,right,mul_temp_shape,pointers.mem,← stack]
    exact values.rightCanonical
  refine {
    cpu := t, pc := mul_entered_pc pc, running := pointers.live.trans live,
    codeLoaded := linked.keeps_code (c.loaded .multiply), codeValid := c.validCode .multiply,
    constantsValid := c.mulPoolValid, squaredValid := c.mulSquareValid,
    leftValid := left.symm ▸ mul_const_valid c y,
    rightValid := right.symm ▸ mul_temp_valid c, resultValid := dst.symm ▸ mul_result_valid c y,
    stackValid := work.symm ▸ mul_frame_valid c,
    leftAlias := fun p both => c.noConstantWrite p (outInside p both.1) (constantInside p both.2),
    rightAlias := dst.symm ▸ right.symm ▸ mul_result_temp_separate c y,
    stackCode := fun p both => c.noCodeWrite p (inside p both.1) ⟨.multiply,both.2⟩,
    stackConstant := fun p both => c.noConstantWrite p (inside p both.1) (pool p both.2),
    stackSquared := fun p both => c.noConstantWrite p (inside p both.1) (squares p both.2),
    stackLeft := fun p both => c.noConstantWrite p (inside p both.1) (constantInside p both.2),
    stackRight := fun p both => mul_frame_scratch c p ⟨work ▸ both.1,mul_temp_inside c (right ▸ both.2)⟩,
    stackOutput := fun p both => mul_frame_scratch c p ⟨work ▸ both.1,mul_result_inside c y (dst ▸ both.2)⟩,
    outputCode := fun p both => c.noCodeWrite p (outInside p both.1) ⟨.multiply,both.2⟩,
    outputConstants := fun p both => c.noConstantWrite p (outInside p both.1) (pool p both.2),
    outputSquared := fun p both => c.noConstantWrite p (outInside p both.1) (squares p both.2),
    stackAlignment := ?_, resultAlignment := ?_, leftAlignment := ?_, rightAlignment := ?_, linkAlignment := ?_,
    readLeft := fun p h => keeps_read linked p 1 (c.readConstants p (constantInside p h)),
    readRight := fun p h => keeps_read linked p 1 (c.readStack p (scratch_inside c (mul_temp_inside c (right ▸ h)))),
    readPool := fun p h => keeps_read linked p 1 (c.readConstants p (pool p h)),
    readSquare := fun p h => keeps_read linked p 1 (c.readConstants p (squares p h)),
    writeOutput := fun p h => keeps_write linked p 1 (c.writeStack p (scratch_inside c (mul_result_inside c y (dst ▸ h)))),
    readStack := fun p h => keeps_read linked p 1 (c.readStack p (mul_frame_inside c (work ▸ h))),
    writeStack := fun p h => keeps_write linked p 1 (c.writeStack p (mul_frame_inside c (work ▸ h))),
    leftLow := leftValue.1, leftHigh := leftValue.2, rightLow := rightValue.1, rightHigh := rightValue.2,
    modulusValue := ?_, inverseValue := ?_, squareValue := ?_ }
  · change (t.sp-384#64) &&& 15#64 = 0#64
    rw [pointers.stack]
    exact BlsFpToBytes.ARM64.stack_aligned_sub _ _ aligned (by decide)
  · change (t.readReg64 .x2).toNat % 8 = 0
    rw [pointers.result]
    exact addrAlign _ _ stackNat off8
  · change (t.readReg64 .x0).toNat % 8 = 0
    rw [pointers.constant,constant]
    exact addrAlign _ _ c.multipliersAligned off8
  · change (t.readReg64 .x1).toNat % 8 = 0
    rw [pointers.temporary]
    exact addrAlign _ _ stackNat (by decide)
  · change ((mulEntered y s).readReg64 .lr).toNat % 4 = 0
    rw [mul_return pc,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,c.alignedPC]
    cases y <;> decide
  · rw [pointers.mem]; exact values.modulus
  · rw [pointers.mem]; exact values.inverse
  · rw [pointers.mem]; exact values.squares

end Crypto.BlsPsi.ARM64
