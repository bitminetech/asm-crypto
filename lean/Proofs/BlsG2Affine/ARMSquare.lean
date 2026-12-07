import Proofs.BlsG2Affine.ARMMultiply
import Proofs.BlsFp6Inverse.ARMContext
import Proofs.BlsFp2Square.ARMTrace

namespace Crypto.BlsG2Affine.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpNeg (ofLE_words)

private abbrev SquareInvocation := Crypto.BlsFp2Square.ARM64.LocalInvocation

def squareBase (base : Address) : Address := childBase base arm64SquareDelta

set_option maxRecDepth 12000 in
theorem square_pool (base : Address) :
    Crypto.BlsFp2Square.ARM64.constants (squareBase base) =
      Crypto.BlsFpInverse.ARM64.modulusArea (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base)) := by
  rw [← multiply_constants]
  change (⟨base + BitVec.ofInt 64 arm64SquareDelta +
      BitVec.ofInt 64 Crypto.BlsFp2Square.arm64MulDelta +
      BitVec.ofNat 64 Crypto.BlsFpMul.arm64ModulusOffset, 56⟩ : Region) =
    ⟨base + BitVec.ofInt 64 arm64MultiplyDelta + BitVec.ofNat 64 Crypto.BlsFp2Mul.arm64ModulusOffset, 56⟩
  simp only [BitVec.add_assoc]
  rfl

set_option maxHeartbeats 2700000 in
def square_invocation {base : Address} (c : Invocation base) {s : State} {offset}
    (output a : Operand) (here : Entered base c.cpu s ⟨output, .square a⟩ offset)
    (ctx : Context base c.cpu s) (readA : a.buffer ≠ .output) (writes : output.buffer ≠ .input)
    (canonical : reduced (read (layout c.cpu) s.mem a)) : SquareInvocation (squareBase base) := by
  let l := layout c.cpu
  have x0 := here.argument0 output rfl
  have x1 := here.argument1 a rfl
  have inArea :
      Crypto.BlsFp2Mul.pairRegion (Crypto.BlsFp2Square.ARM64.layout s).input = a.area l := by
    change (⟨s.readReg64 .x1, 96⟩ : Region) = _
    rw [x1]
    rfl
  have outArea :
      Crypto.BlsFp2Mul.pairRegion (Crypto.BlsFp2Square.ARM64.layout s).output = output.area l := by
    change (⟨s.readReg64 .x0, 96⟩ : Region) = _
    rw [x0]
    rfl
  have valid := valid_layout c
  have inside (p : Address) (h : (Crypto.BlsFp2Square.ARM64.stack s).Contains p) :
      (layout c.cpu).child.Contains p :=
    child_frame_inside c here.pointers 320 (by decide) (by decide) p h
  have included (p : Address) (h : (Crypto.BlsFp2Square.ARM64.stack s).Contains p) :
      (scope base c.cpu).exclusive p := .inr (child_inside c p (inside p h))
  have pool (p : Address) (h : (Crypto.BlsFp2Square.ARM64.constants (squareBase base)).Contains p) :
      constantMember base p := by
    rw [square_pool] at h
    exact .inl (.inr (.inr h))
  have constants := constant_fields c ctx
  refine {
    cpu := s
    pc := here.pc
    live := here.live
    map := fun im => ctx.loaded (.square im)
    codesValid := fun im => c.validCode (.square im)
    inputValid := inArea.symm ▸ a.valid valid
    outputValid := outArea.symm ▸ output.valid valid
    stackValid := child_frame_valid c here.pointers 320 (by decide) (by decide)
    poolValid := (square_pool base).symm ▸ c.modulusValid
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
      exact fun p h => c.noCodeWrite p (writable_op c output writes p h.1) ⟨.square im, h.2⟩
    stackPool := fun p h => c.noConstantWrite p (included p h.1) (pool p h.2)
    outputPool := by
      rw [outArea]
      exact fun p h => c.noConstantWrite p (writable_op c output writes p h.1) (pool p h.2)
    shares := ?_
    readInput := by rw [inArea]; exact ctx.readOperand c a readA
    writeOutput := by rw [outArea]; exact ctx.writeOperand c output writes
    readStack := fun p h => ctx.read p (c.readStack p (child_inside c p (inside p h)))
    writeStack := fun p h => ctx.write p (c.writeStack p (child_inside c p (inside p h)))
    readPool := fun p h => ctx.read p (c.readConstants p (pool p h))
    inputCanonical := ?_
    modulus := by rw [square_pool]; exact constants.2.2.1.trans c.modulusValue
    inverse := by rw [square_pool]; exact constants.2.2.2.trans c.inverseValue
    spAligned := work_aligned c here.pointers
    saveAligned := ?_
    leafAligned := ?_
    returnAligned := here.linkAligned
    inputAligned := by change (s.readReg64 .x1).toNat % 8 = 0; rw [x1]; exact address_aligned c a
    outputAligned := by change (s.readReg64 .x0).toNat % 8 = 0; rw [x0]; exact address_aligned c output }
  · by_cases same : output = a
    · apply Or.inl
      change s.readReg64 .x0 = s.readReg64 .x1
      rw [x0, x1, same]
    · apply Or.inr
      rw [outArea, inArea]
      exact Operand.disjoint valid same
  · change (Crypto.BlsFp2Mul.coeffs s.mem (s.readReg64 .x1)).canonical
    rw [x1]
    exact canonical
  · exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq (work_aligned c here.pointers)) (by decide)
  · change (s.sp - 320#64) &&& 15#64 = 0#64
    exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq (work_aligned c here.pointers)) (by decide)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 14000 in
theorem square_run {base : Address} (c : Invocation base) {s : State} {offset}
    (output a : Operand) (here : Entered base c.cpu s ⟨output, .square a⟩ offset)
    (ctx : Context base c.cpu s) (readA : a.buffer ≠ .output) (writes : output.buffer ≠ .input)
    (canon : reduced (read (layout c.cpu) s.mem a)) :
    let out := Crypto.BlsFp2Square.ARM64.complete s
    ∃ trace, ChildResult base c.cpu s out ⟨output, .square a⟩ trace ∧
      Crypto.BlsFp2Square.ARM64.CallRun (squareBase base) s trace := by
  let call := square_invocation c output a here ctx readA writes canon
  let out := Crypto.BlsFp2Square.ARM64.complete s
  have x0 := here.argument0 output rfl
  have x1 := here.argument1 a rfl
  obtain ⟨trace, replay, result, observed, frame⟩ := Crypto.BlsFp2Square.ARM64.full_run call
  have outside (p : Address) (childOutside : ¬(layout c.cpu).child.Contains p)
      (outOutside : ¬((output).area (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply frame p
    intro writes
    rcases writes with resultHit | stackHit
    · change (⟨s.readReg64 .x0, 96⟩ : Region).Contains p at resultHit
      rw [x0] at resultHit
      exact outOutside resultHit
    · exact childOutside (child_frame_inside c here.pointers 320 (by decide) (by decide) p stackHit)
  refine ⟨trace, ⟨embed_square replay, ⟨?_, ?_⟩, outside,
    result.returns, result.live, result.stack, Crypto.BlsFp6Inverse.ARM64.register_frame_of_saved result.platform result.saved⟩, observed⟩
  · have eq := result.value
    change (Crypto.BlsFp2Mul.coeffs out.mem (s.readReg64 .x0)).values =
      Crypto.BlsFp2Square.reference (Crypto.BlsFp2Mul.coeffs s.mem (s.readReg64 .x1)).bytes at eq
    rw [x0, x1, Crypto.BlsFp6Inverse.square_agrees] at eq
    simp only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] at eq
    exact eq
  · intro op other
    exact read_kept (valid_layout c) other.symm outside

end Crypto.BlsG2Affine.ARM64
