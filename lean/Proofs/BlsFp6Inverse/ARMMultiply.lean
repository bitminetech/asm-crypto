import Proofs.BlsFp6Inverse.ARMInverse
import Proofs.BlsFp2Mul.ARMTraceExact

namespace Crypto.BlsFp6Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsFp6Mul (reduced product_reference)
open Crypto.BlsFp6Mul.ARM64 (packed_words packed_coefficients encoded_representation)
open Crypto.Kzg.FrMul (pack)

private abbrev MultiplyInvocation := Crypto.BlsFp6Mul.ARM64.LeafMul.Invocation

def multiplyBase (base : Address) : Address := childBase base arm64MulDelta

theorem multiply_constants (base : Address) :
    Crypto.BlsFp2Mul.ARM64.constants (multiplyBase base) =
      Crypto.BlsFpInverse.ARM64.modulusArea
        (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base)) := by
  unfold Crypto.BlsFp2Mul.ARM64.constants Crypto.BlsFpInverse.ARM64.modulusArea
    Crypto.BlsFpMul.ARM64.modulusRegion Crypto.BlsFpInverse.ARM64.mulAt
    Crypto.BlsFpPow.ARM64.productBase Crypto.BlsFpInverse.ARM64.powAt
    Crypto.BlsFp2Inverse.ARM64.inverseAt Crypto.BlsFp2Inverse.ARM64.operationAt
    multiplyBase inverseBase childBase
  simp only [BitVec.add_assoc]
  rfl

private theorem aliases {l : Layout} (valid : l.Valid) (a b : Operand) :
    (a.region l).base = (b.region l).base ∨ (a.region l).Disjoint (b.region l) := by
  by_cases same : a = b
  · exact .inl (congrArg (fun p => (p.region l).base) same)
  · exact .inr (Operand.disjoint valid same)

set_option maxHeartbeats 4000000 in
def multiply_invocation {base : Address} (c : Invocation base) {s : State} {offset : Nat}
    (i : Fin 8) (a b : Operand) (here : Entered base c.cpu s ⟨i, .multiply a b⟩ offset)
    (ctx : Context base c.cpu s) (readA : a.group ≠ .result) (readB : b.group ≠ .result)
    (canonA : reduced (read (layout c.cpu) s.mem a)) (canonB : reduced (read (layout c.cpu) s.mem b)) :
    MultiplyInvocation (multiplyBase base) := by
  let l := layout c.cpu
  let output := Operand.work i
  have x0 := here.argument0 output rfl
  have x1 := here.argument1 a rfl
  have x2 := here.argument2 b rfl
  have dst : Crypto.BlsFp2Mul.ARM64.result s = output.region l := by
    change (⟨s.readReg64 .x0, 96⟩ : Region) = _
    rw [x0]
    rfl
  have left : Crypto.BlsFp2Mul.ARM64.left s = a.region l := by
    change (⟨s.readReg64 .x1, 96⟩ : Region) = _
    rw [x1]
    rfl
  have right : Crypto.BlsFp2Mul.ARM64.right s = b.region l := by
    change (⟨s.readReg64 .x2, 96⟩ : Region) = _
    rw [x2]
    rfl
  have stack : Crypto.BlsFp2Mul.ARM64.stackRegion s = childFrame s 384 := rfl
  have valid := valid_layout c
  have writ p (h : (output.region l).Contains p) : (scope base c.cpu).exclusive p :=
    writable_op c output (Operand.work_writable i) p h
  have inside p (h : (Crypto.BlsFp2Mul.ARM64.stackRegion s).Contains p) :
      (scope base c.cpu).exclusive p :=
    .inr (child_inside c p (child_frame_inside c here.pointers 384 (by decide) (by decide) p (stack ▸ h)))
  have separate (op : Operand) (p : Address)
      (h : (Crypto.BlsFp2Mul.ARM64.stackRegion s).Contains p ∧ (op.region l).Contains p) : False :=
    Operand.outsideChild valid op h.2 (child_frame_inside c here.pointers 384 (by decide) (by decide) p (stack ▸ h.1))
  have pool (p : Address) (h : (Crypto.BlsFp2Mul.ARM64.constants (multiplyBase base)).Contains p) :
      constantMember base p := by
    rw [multiply_constants] at h
    exact .inl (.inr (.inr h))
  have constant := constant_fields c ctx
  let modulusAddr := (Crypto.BlsFp2Mul.ARM64.constants (multiplyBase base)).base
  have modulusEqual : modulusAddr =
      (Crypto.BlsFpInverse.ARM64.modulusArea (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))).base :=
    congrArg Region.base (multiply_constants base)
  have aValue : Crypto.BlsFp2Mul.ARM64.values s.mem (a.address l) = read l s.mem a :=
    packed_coefficients _ _
  have bValue : Crypto.BlsFp2Mul.ARM64.values s.mem (b.address l) = read l s.mem b :=
    packed_coefficients _ _
  refine {
    cpu := s
    pc := here.pc
    running := here.live
    codeLoaded := ctx.loaded .multiply
    codeValid := c.validCode .multiply
    constantsValid := (multiply_constants base).symm ▸ c.modulusValid
    squaredValid := c.validSquare
    leftValid := left.symm ▸ a.valid valid
    rightValid := right.symm ▸ b.valid valid
    resultValid := dst.symm ▸ output.valid valid
    stackValid := stack.symm ▸ child_frame_valid c here.pointers 384 (by decide) (by decide)
    leftAlias := by rw [dst, left]; exact aliases valid output a
    rightAlias := by rw [dst, right]; exact aliases valid output b
    stackCode := fun p h => c.noCodeWrite p (inside p h.1) ⟨.multiply, h.2⟩
    stackConstant := fun p h => c.noConstantWrite p (inside p h.1) (pool p h.2)
    stackSquared := fun p h => c.noConstantWrite p (inside p h.1) (.inr h.2)
    stackLeft := by rw [left]; exact separate a
    stackRight := by rw [right]; exact separate b
    stackOutput := by rw [dst]; exact separate output
    outputCode := by rw [dst]; exact fun p h => c.noCodeWrite p (writ p h.1) ⟨.multiply, h.2⟩
    outputConstants := by rw [dst]; exact fun p h => c.noConstantWrite p (writ p h.1) (pool p h.2)
    outputSquared := by rw [dst]; exact fun p h => c.noConstantWrite p (writ p h.1) (.inr h.2)
    stackAlignment := ?_
    resultAlignment := by rw [dst]; exact address_aligned c output
    leftAlignment := by rw [left]; exact address_aligned c a
    rightAlignment := by rw [right]; exact address_aligned c b
    linkAlignment := here.linkAligned
    readLeft := by rw [left]; exact ctx.readOperand c a readA
    readRight := by rw [right]; exact ctx.readOperand c b readB
    readPool := fun p h => ctx.read p (c.readConstants p (pool p h))
    readSquare := fun p h => ctx.read p (c.readConstants p (.inr h))
    writeOutput := by rw [dst]; exact ctx.writeOperand c output (Operand.work_writable i)
    readStack := fun p h => ctx.read p (c.readStack p (child_inside c p
      (child_frame_inside c here.pointers 384 (by decide) (by decide) p (stack ▸ h))))
    writeStack := fun p h => ctx.write p (c.writeStack p (child_inside c p
      (child_frame_inside c here.pointers 384 (by decide) (by decide) p (stack ▸ h))))
    leftLow := ?_
    leftHigh := ?_
    rightLow := ?_
    rightHigh := ?_
    modulusValue := ?_
    inverseValue := ?_
    squareValue := ?_ }
  · change (s.sp - 384#64) &&& 15#64 = 0#64
    exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq (work_aligned c here.pointers)) (by decide)
  · rw [left]; exact (congrArg (fun pair => pair.1 < Crypto.BlsFpNeg.modulus) aValue).mpr canonA.1
  · rw [left]; exact (congrArg (fun pair => pair.2 < Crypto.BlsFpNeg.modulus) aValue).mpr canonA.2
  · rw [right]; exact (congrArg (fun pair => pair.1 < Crypto.BlsFpNeg.modulus) bValue).mpr canonB.1
  · rw [right]; exact (congrArg (fun pair => pair.2 < Crypto.BlsFpNeg.modulus) bValue).mpr canonB.2
  · change pack (Crypto.BlsFp2Mul.ARM64.readWords s.mem modulusAddr 6) = _
    rw [packed_words, modulusEqual, constant.2.2.1, c.modulusValue]
    decide +kernel
  · change s.mem.read64 (modulusAddr + 48#64) = _
    rw [modulusEqual, constant.2.2.2]
    exact c.inverseValue
  · have same := Crypto.BlsFp2Mul.ARM64.readWords_of_cells _ _ c.validSquare
      (fun p held => ctx.constants p (.inr held))
    exact (congrArg pack same).trans c.squareValue

attribute [local irreducible] runDecoded

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 19000 in
theorem multiply_run {base : Address} (c : Invocation base) {s : State} {offset}
    (i : Fin 8) (a b : Operand) (here : Entered base c.cpu s ⟨i, .multiply a b⟩ offset)
    (ctx : Context base c.cpu s) (readA : a.group ≠ .result) (readB : b.group ≠ .result)
    (canonA : reduced (read (layout c.cpu) s.mem a)) (canonB : reduced (read (layout c.cpu) s.mem b)) :
    let out := runDecoded Crypto.BlsFp2Mul.ARM64.code s
    ∃ events, ChildResult base c.cpu s out ⟨i, .multiply a b⟩ events ∧
      Replay (imageAt base .multiply) s Crypto.BlsFp2Mul.ARM64.code events out := by
  let child := multiply_invocation c i a b here ctx readA readB canonA canonB
  let out := runDecoded Crypto.BlsFp2Mul.ARM64.code s
  obtain ⟨answer, ret, live, abi, frame⟩ := Crypto.BlsFp6Mul.ARM64.LeafMul.full_serial child
  have x0 := here.argument0 (.work i) rfl
  have x1 := here.argument1 a rfl
  have x2 := here.argument2 b rfl
  change Crypto.BlsFp2Mul.ARM64.values out.mem (s.readReg64 .x0) =
    Crypto.BlsFp2Mul.reference (Crypto.BlsFp2Mul.ARM64.encoded s.mem (s.readReg64 .x1))
      (Crypto.BlsFp2Mul.ARM64.encoded s.mem (s.readReg64 .x2)) at answer
  rw [packed_coefficients, ← product_reference, encoded_representation, encoded_representation, x0, x1, x2]
    at answer
  change out.status = .Running at live
  obtain ⟨events, replay⟩ := Crypto.BlsFp2Mul.ARM64.path_of_running
    (show s.pc = multiplyBase base from here.pc) (ctx.loaded .multiply) live
  have outside (p : Address) (childOutside : ¬(layout c.cpu).child.Contains p)
      (outOutside : ¬((Operand.work i).region (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply frame p
    · change ¬(⟨s.readReg64 .x0, 96⟩ : Region).Contains p
      rw [x0]
      exact outOutside
    · intro stackHit
      exact childOutside (child_frame_inside c here.pointers 384 (by decide) (by decide) p stackHit)
  have exactReplay : Replay (imageAt base .multiply) s Crypto.BlsFp2Mul.ARM64.code events out := replay
  have path : LinkedExecution (imageAt base) s events out :=
    @replay_linked Image (imageAt base) .multiply s out Crypto.BlsFp2Mul.ARM64.code events
      exactReplay Crypto.BlsFp2Mul.ARM64.allowedCode
  refine ⟨events, ⟨path, ⟨answer, ?_⟩, outside, ret, live, abi.stack,
    Crypto.BlsFp6Mul.ARM64.ModeledCPUABI.register_frame abi⟩, exactReplay⟩
  intro op other
  exact preserves_read (valid_layout c) other.symm outside

end Crypto.BlsFp6Inverse.ARM64
