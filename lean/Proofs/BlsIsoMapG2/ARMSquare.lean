import Proofs.BlsIsoMapG2.ARMAddSubAccess
import Proofs.BlsFp2SquareStandard.ARMTrace

namespace Crypto.BlsIsoMapG2.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpNeg (ofLE_words)

private abbrev SquareInvocation := Crypto.BlsFp2SquareStandard.ARM64.LocalInvocation

set_option maxHeartbeats 4000000 in
def square_invocation {base : Address} (c : Invocation base) {s : State} {offset}
    (i : Fin 8) (a : Operand) (here : Entered base c.cpu s ⟨i, .square a⟩ offset)
    (ctx : Context base c.cpu s) (fresh : Operand.work i ≠ a)
    (canonical : reduced (read (layout c.cpu) s.mem a)) : SquareInvocation (squareBase base) := by
  let l := layout c.cpu
  let out := Operand.work i
  have x1 := here.argument1 out rfl
  have x0 := here.argument0 a rfl
  have inArea :
      Crypto.BlsFp2Mul.pairRegion (Crypto.BlsFp2SquareStandard.ARM64.layout s).input = a.region l := by
    change (⟨s.readReg64 .x0, 96⟩ : Region) = _
    rw [x0]
    rfl
  have outArea :
      Crypto.BlsFp2Mul.pairRegion (Crypto.BlsFp2SquareStandard.ARM64.layout s).output = out.region l := by
    change (⟨s.readReg64 .x1, 96⟩ : Region) = _
    rw [x1]
    rfl
  have writes : ∀ b, out.group ≠ .input b := Operand.work_writable i
  have valid := valid_layout c
  have inside (p : Address) (h : (Crypto.BlsFp2SquareStandard.ARM64.stack s).Contains p) :
      (layout c.cpu).child.Contains p :=
    child_frame_inside c here.pointers 320 (by decide) (by decide) p h
  have included (p : Address) (h : (Crypto.BlsFp2SquareStandard.ARM64.stack s).Contains p) :
      (scope base c.cpu).exclusive p := .inr (child_inside c p (inside p h))
  have constant := pool_fields c ctx (squarePool base .multiply) (c.squarePoolValid .multiply)
    rfl (square_pool_held base .multiply)
  refine {
    cpu := s
    pc := here.pc
    live := here.live
    map := fun im => ctx.loaded (.square im)
    codesValid := fun im => c.validCode (.square im)
    inputValid := inArea.symm ▸ a.valid valid
    outputValid := outArea.symm ▸ out.valid valid
    stackValid := child_frame_valid c here.pointers 320 (by decide) (by decide)
    poolValid := c.squarePoolValid
    stackInput := by
      rw [inArea]
      exact fun p h => Operand.outsideChild valid a h.2 (inside p h.1)
    stackOutput := by
      rw [outArea]
      exact fun p h => Operand.outsideChild valid out h.2 (inside p h.1)
    stackCode := fun im p h => c.noCodeWrite p (included p h.1) ⟨.square im, h.2⟩
    outputCode := by
      intro im
      rw [outArea]
      exact fun p h => c.noCodeWrite p (writable_op c out writes p h.1) ⟨.square im, h.2⟩
    stackPool := fun op p h => c.noConstantWrite p (included p h.1) (square_pool_held base op p h.2)
    outputPool := by
      intro op
      rw [outArea]
      exact fun p h => c.noConstantWrite p (writable_op c out writes p h.1) (square_pool_held base op p h.2)
    shares := ?_
    readInput := by rw [inArea]; exact ctx.readOperand c a
    writeOutput := by rw [outArea]; exact ctx.writeOperand c out writes
    readStack := fun p h => ctx.read p (c.readStack p (child_inside c p (inside p h)))
    writeStack := fun p h => ctx.write p (c.writeStack p (child_inside c p (inside p h)))
    readPool := fun op p h => ctx.read p (c.readConstants p (square_pool_held base op p h))
    inputCanonical := ?_
    modulus := current_modulus c ctx
    inverse := constant.2.trans c.squareInverse
    spAligned := work_aligned c here.pointers
    saveAligned := ?_
    leafAligned := ?_
    returnAligned := here.linkAligned
    inputAligned := by change (s.readReg64 .x0).toNat % 8 = 0; rw [x0]; exact address_aligned c a
    outputAligned := by change (s.readReg64 .x1).toNat % 8 = 0; rw [x1]; exact address_aligned c out }
  · rw [outArea, inArea]
    exact Operand.disjoint valid fresh
  · change (Crypto.BlsFp2Mul.coeffs s.mem (s.readReg64 .x0)).canonical
    rw [x0]
    exact canonical
  · exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq (work_aligned c here.pointers)) (by decide)
  · change (s.sp - 320#64) &&& 15#64 = 0#64
    exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq (work_aligned c here.pointers)) (by decide)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 14000 in
theorem square_run {base : Address} (c : Invocation base) {s : State} {offset}
    (i : Fin 8) (a : Operand) (here : Entered base c.cpu s ⟨i, .square a⟩ offset)
    (ctx : Context base c.cpu s) (fresh : Operand.work i ≠ a)
    (canon : reduced (read (layout c.cpu) s.mem a)) :
    let out := Crypto.BlsFp2SquareStandard.ARM64.complete s
    ∃ trace, ChildResult base c.cpu s out ⟨i, .square a⟩ trace ∧
      Crypto.BlsFp2SquareStandard.ARM64.CallRun (squareBase base) s trace := by
  let call := square_invocation c i a here ctx fresh canon
  let out := Crypto.BlsFp2SquareStandard.ARM64.complete s
  have x1 := here.argument1 (.work i) rfl
  have x0 := here.argument0 a rfl
  obtain ⟨trace, replay, result, observed, frame⟩ := Crypto.BlsFp2SquareStandard.ARM64.full_run call
  have outside (p : Address) (childOutside : ¬(layout c.cpu).child.Contains p)
      (outOutside : ¬((Operand.work i).region (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply frame p
    intro writes
    rcases writes with resultHit | stackHit
    · change (⟨s.readReg64 .x1, 96⟩ : Region).Contains p at resultHit
      rw [x1] at resultHit
      exact outOutside resultHit
    · exact childOutside (child_frame_inside c here.pointers 320 (by decide) (by decide) p stackHit)
  refine ⟨trace, ⟨embed_square replay, ⟨?_, ?_⟩, outside,
    result.returns, result.live, result.stack, register_frame_of_saved result.platform result.saved⟩, observed⟩
  · have eq := result.value
    change (Crypto.BlsFp2Mul.coeffs out.mem (s.readReg64 .x1)).values =
      Crypto.BlsFp2SquareStandard.ethlibReference (Crypto.BlsFp2Mul.coeffs s.mem (s.readReg64 .x0)).bytes at eq
    have agreement := Crypto.BlsFp2SquareStandard.ethlib_agreement
      (Crypto.BlsFp2Mul.coeffs s.mem (a.address (layout c.cpu))).bytes
      (by simpa only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] using canon.1)
      (by simpa only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] using canon.2)
    rw [x1, x0, agreement, square_agrees] at eq
    simp only [Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words] at eq
    exact eq
  · intro op other
    exact preserves_read (valid_layout c) other.symm outside

end Crypto.BlsIsoMapG2.ARM64
