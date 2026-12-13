import Proofs.BlsG2Affine.ARMMultiply
import Proofs.BlsFp6Inverse.ARMSavedFrame
import Proofs.BlsFp2SquareStandard.ARMTrace
import Proofs.BlsFp2SquareStandard.ARMEqual

namespace Crypto.BlsG2Affine.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpNeg (ofLE_words)

private abbrev SquareInvocation := Crypto.BlsFp2SquareStandard.ARM64.LocalInvocation

set_option maxRecDepth 12000 in
theorem square_pool (base : Address) :
    Crypto.BlsFp2SquareStandard.ARM64.constants (squareBase base) .multiply =
      Crypto.BlsFpInverse.ARM64.Standard.modulusArea (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base)) := by
  unfold Crypto.BlsFp2SquareStandard.ARM64.constants Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    Crypto.BlsFpMul.ARM64.StandardCall.modulusRegion Crypto.BlsFpInverse.ARM64.Standard.mulAt
    Crypto.BlsFpPow.ARM64.Standard.productBase Crypto.BlsFpInverse.ARM64.Standard.powAt
    Crypto.BlsFp2Inverse.ARM64.inverseAt Crypto.BlsFp2Inverse.ARM64.operationAt
    squareBase inverseBase childBase
  simp only [BitVec.add_assoc]
  congr 2

set_option maxHeartbeats 2700000 in
def square_invocation {base : Address} (c : Invocation base) {s : State} {offset}
    (output a : Operand) (here : Entered base c.cpu s ⟨output, .square a⟩ offset)
    (ctx : Context base c.cpu s) (readA : a.buffer ≠ .output) (writes : output.buffer ≠ .input)
    (separateOperands : (⟨output, .square a⟩ : Site).destination ≠ a)
    (canonical : reduced (read (layout c.cpu) s.mem a)) : SquareInvocation (squareBase base) := by
  let l := layout c.cpu
  let dest := (⟨output, .square a⟩ : Site).destination
  have x0 := here.argument0 a rfl
  have x1 := here.argument1 dest rfl
  have writable : dest.buffer ≠ .input := by
    unfold dest Site.destination
    cases output <;> simp_all [Operand.buffer]
  have inArea :
      Crypto.BlsFp2Mul.pairRegion (Crypto.BlsFp2SquareStandard.ARM64.layout s).input = a.area l := by
    change (⟨s.readReg64 .x0, 96⟩ : Region) = _
    rw [x0]
    rfl
  have outArea :
      Crypto.BlsFp2Mul.pairRegion (Crypto.BlsFp2SquareStandard.ARM64.layout s).output = dest.area l := by
    change (⟨s.readReg64 .x1, 96⟩ : Region) = _
    rw [x1]
    rfl
  have valid := valid_layout c
  have inside (p : Address) (h : (Crypto.BlsFp2SquareStandard.ARM64.stack s).Contains p) :
      (layout c.cpu).child.Contains p :=
    child_frame_inside c here.pointers 320 (by decide) (by decide) p h
  have included (p : Address) (h : (Crypto.BlsFp2SquareStandard.ARM64.stack s).Contains p) :
      (scope base c.cpu).exclusive p := .inr (child_inside c p (inside p h))
  have pool (op : Crypto.BlsFp2SquareStandard.Operation) (p : Address)
      (h : (Crypto.BlsFp2SquareStandard.ARM64.constants (squareBase base) op).Contains p) :
      constantMember base p := .inr (.inr (.inr ⟨op, h⟩))
  have constants := constant_fields c ctx
  have width (op : Crypto.BlsFp2SquareStandard.Operation) :
      48 ≤ (Crypto.BlsFp2SquareStandard.ARM64.constants (squareBase base) op).bytes := by
    cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide
  refine {
    cpu := s
    pc := here.pc
    live := here.live
    map := fun im => ctx.loaded (.square im)
    codesValid := fun im => c.validCode (.square im)
    inputValid := inArea.symm ▸ a.valid valid
    outputValid := outArea.symm ▸ dest.valid valid
    stackValid := child_frame_valid c here.pointers 320 (by decide) (by decide)
    poolValid := c.squarePoolValid
    stackInput := by
      rw [inArea]
      exact fun p h => Operand.outsideChild valid h.2 (inside p h.1)
    stackOutput := by
      rw [outArea]
      exact fun p h => Operand.outsideChild valid h.2 (inside p h.1)
    stackCode := fun im p h => c.noCodeWrite p (included p h.1) ⟨.square im, h.2⟩
    outputCode := by
      intro im
      rw [outArea]
      exact fun p h => c.noCodeWrite p (writable_op c dest writable p h.1) ⟨.square im, h.2⟩
    stackPool := fun op p h => c.noConstantWrite p (included p h.1) (pool op p h.2)
    outputPool := by
      intro op
      rw [outArea]
      exact fun p h => c.noConstantWrite p (writable_op c dest writable p h.1) (pool op p h.2)
    shares := by rw [outArea, inArea]; exact Operand.disjoint valid separateOperands
    readInput := by rw [inArea]; exact ctx.readOperand c a readA
    writeOutput := by rw [outArea]; exact ctx.writeOperand c dest writable
    readStack := fun p h => ctx.read p (c.readStack p (child_inside c p (inside p h)))
    writeStack := fun p h => ctx.write p (c.writeStack p (child_inside c p (inside p h)))
    readPool := fun op p h => ctx.read p (c.readConstants p (pool op p h))
    inputCanonical := ?_
    modulus := fun op => (Crypto.BlsFp2Mul.read_field_agree _
      (Nat.le_trans (Nat.add_le_add_left (width op) _) (c.squarePoolValid op))
      (fun p h => ctx.constants p (pool op p
        ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (width op) _)⟩))).trans (c.squarePoolValue op)
    inverse := by rw [square_pool]; exact constants.2.2.2.trans c.inverseValue
    spAligned := work_aligned c here.pointers
    saveAligned := ?_
    leafAligned := ?_
    returnAligned := here.linkAligned
    inputAligned := by change (s.readReg64 .x0).toNat % 8 = 0; rw [x0]; exact address_aligned c a
    outputAligned := by change (s.readReg64 .x1).toNat % 8 = 0; rw [x1]; exact address_aligned c dest }
  · change (Crypto.BlsFp2Mul.coeffs s.mem (s.readReg64 .x0)).canonical
    rw [x0]
    exact canonical
  · exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq (work_aligned c here.pointers)) (by decide)
  · change (s.sp - 320#64) &&& 15#64 = 0#64
    exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq (work_aligned c here.pointers)) (by decide)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 14000 in
theorem square_run {base : Address} (c : Invocation base) {s : State} {offset}
    (output a : Operand) (here : Entered base c.cpu s ⟨output, .square a⟩ offset)
    (ctx : Context base c.cpu s) (readA : a.buffer ≠ .output) (writes : output.buffer ≠ .input)
    (separateOperands : (⟨output, .square a⟩ : Site).destination ≠ a)
    (canon : reduced (read (layout c.cpu) s.mem a)) :
    let out := Crypto.BlsFp2SquareStandard.ARM64.complete s
    let dest := (⟨output, .square a⟩ : Site).destination
    ∃ trace, ChildResult base c.cpu s out ⟨dest, .square a⟩ trace ∧
      Crypto.BlsFp2SquareStandard.ARM64.CallRun (squareBase base) s trace := by
  let call := square_invocation c output a here ctx readA writes separateOperands canon
  let out := Crypto.BlsFp2SquareStandard.ARM64.complete s
  let dest := (⟨output, .square a⟩ : Site).destination
  have x0 := here.argument0 a rfl
  have x1 := here.argument1 dest rfl
  obtain ⟨trace, replay, result, observed, frame⟩ := Crypto.BlsFp2SquareStandard.ARM64.full_run call
  have outside (p : Address) (childOutside : ¬(layout c.cpu).child.Contains p)
      (outOutside : ¬(dest.area (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply frame p
    intro writes
    rcases writes with resultHit | stackHit
    · change (⟨s.readReg64 .x1, 96⟩ : Region).Contains p at resultHit
      rw [x1] at resultHit
      exact outOutside resultHit
    · exact childOutside (child_frame_inside c here.pointers 320 (by decide) (by decide) p stackHit)
  have numeric : read (layout c.cpu) out.mem dest = Operation.evaluate (read (layout c.cpu) s.mem) (.square a) := by
    have eq := result.value
    change (Crypto.BlsFp2Mul.coeffs out.mem (s.readReg64 .x1)).values =
      Crypto.BlsFp2SquareStandard.ethlibReference (Crypto.BlsFp2Mul.coeffs s.mem (s.readReg64 .x0)).bytes at eq
    rw [Crypto.BlsFp2SquareStandard.ethlib_agreement _ (by
      simpa only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] using call.inputCanonical.1) (by
      simpa only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] using call.inputCanonical.2),
      x0, x1, Crypto.BlsFp6Inverse.square_agrees] at eq
    simp only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] at eq
    exact eq
  refine ⟨trace, ⟨embed_square replay, ⟨numeric, ?_, ?_⟩, outside,
    result.returns, result.live, result.stack, Crypto.BlsFp6Inverse.ARM64.register_frame_of_saved result.platform result.saved⟩, observed⟩
  · rw [show (⟨dest, .square a⟩ : Site).destination = dest from Site.destination_idempotent ⟨output, .square a⟩]
    exact numeric
  · intro op other _
    exact read_kept (valid_layout c) other.symm outside

end Crypto.BlsG2Affine.ARM64
