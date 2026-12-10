import Proofs.BlsFpSqrt.ARMStandardPowerFacts
import Proofs.BlsFpPow.ARMStandardSerial
import Proofs.BlsFpSqrt.ARMStandardView
namespace Crypto.BlsFpSqrt.ARM64.Standard
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem restrictPerm restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec)
open Crypto.BlsFpPow.ARM64.Standard (wrapperArea productArea)
open Classical

/-- Invoke the child with the permission view of its own output, stack and read regions. -/
noncomputable def powerInvocation {base : Address} (c : Invocation base) {trace : List InstructionObservation}
    (front : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) :
    Crypto.BlsFpPow.ARM64.Standard.Invocation (powAt base) := by
  refine {
    cpu := narrowedPower base c.cpu
    live := projected_live c
    pc := projected_pc c
    wrapperLoaded := ?_
    productLoaded := ?_
    validWrapper := c.codeValid .power
    validProduct := ?_
    validOne := c.oneValid
    validPool := ?_
    validInput := (projected_input_area c).symm ▸ c.inputValid
    validOutput := (projected_candidate_area c).symm ▸ (stack_subset c 944 48 (by decide)).1
    validExponent := (projected_exponent_area c).symm ▸ c.exponentValid
    validStack := (projected_stack_area c).symm ▸ (stack_subset c 0 944 (by decide)).1
    stackNonwrapping := projected_stack_available c
    stackAligned := projected_aligned c
    returnAligned := projected_return_aligned c
    inputAligned := projected_input_aligned c
    outputAligned := projected_output_aligned c
    exponentAligned := projected_exponent_aligned c
    outputInput := transport_disjoint (projected_candidate_area c) (projected_input_area c) (candidate_no_input c)
    outputExponent := transport_disjoint (projected_candidate_area c) (projected_exponent_area c) (candidate_no_exponent c)
    stackInput := transport_disjoint (projected_stack_area c) (projected_input_area c) (child_no_input c)
    stackOutput := transport_disjoint (projected_stack_area c) (projected_candidate_area c) (child_no_candidate c)
    stackExponent := transport_disjoint (projected_stack_area c) (projected_exponent_area c) (child_no_exponent c)
    codeDisjoint := fun p owned code => c.codeDisjoint p
      (.inr (child_exclusive c p (projected_exclusive c p owned))) (child_code base p code)
    constantsDisjoint := ?_
    inputRead := mask_input_grant c
    outputWrite := fun p hit => narrow_write c p (.inl (narrow_output base c.cpu ▸ hit))
      ((frame_write c p 1).trans (c.writeStack p (candidate_inside c (projected_candidate_area c ▸ hit))))
    exponentRead := fun p hit => narrow_read c p (.inl (.inr (.inr (.inl (narrow_exponent base c.cpu ▸ hit)))))
      (frame_read c p (c.readConstants p (.inl (projected_exponent_area c ▸ hit))))
    stackRead := fun p hit => narrow_read c p (.inr (.inr (narrow_stack base c.cpu ▸ hit)))
      (frame_read c p (c.readStack p (child_inside c (projected_stack_area c ▸ hit))))
    stackWrite := fun p hit => narrow_write c p (.inr (narrow_stack base c.cpu ▸ hit))
      ((frame_write c p 1).trans (c.writeStack p (child_inside c (projected_stack_area c ▸ hit))))
    oneRead := fun p hit => narrow_read c p (.inl (.inr (.inl (.inl hit))))
      (frame_read c p (c.readConstants p (.inr (.inl hit))))
    poolRead := fun p hit => narrow_read c p (.inl (.inr (.inl (.inr hit))))
      (frame_read c p (c.readConstants p (.inr (.inr (child_pool base ▸ hit)))))
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    canonical := ?_
    permissions := projected_permissions c }
  · rw [narrow_mem]
    exact narrow_code (front.keeps_code (c.loaded .power)) (code_held c .wrapper)
  · rw [narrow_mem]
    apply narrow_code _ (code_held c .product)
    have image := front.keeps_code (c.loaded .multiply)
    simpa only [Crypto.BlsFpPow.ARM64.Standard.imageAt, nested_product_address] using image
  · simpa only [Crypto.BlsFpPow.ARM64.Standard.productArea, nested_product_address] using c.codeValid .multiply
  · rw [child_pool]; exact c.modulusValid
  · intro p owned constant
    apply c.constantsDisjoint p (.inr (child_exclusive c p (projected_exclusive c p owned)))
    rcases constant with one | pool
    · exact .inr (.inl one)
    · exact .inr (.inr (child_pool base ▸ pool))
  · change (readWords (narrowedPower base c.cpu).mem (oneArea base).base).value = _
    rw [projected_word, saved_one c]
    exact c.oneValue
  · rw [child_pool]
    change readWords (narrowedPower base c.cpu).mem (modulusArea base).base = _
    rw [projected_word, saved_modulus c]
    exact c.modulusValue
  · rw [child_pool]
    change (restrictMem (powerScope base c.cpu) (poweredEntry c.cpu).mem).read64 _ = _
    rw [restricted_read64, saved_inverse c]
    exact c.inverseValue
  · rw [projected_input_area c]
    change (readWords (narrowedPower base c.cpu).mem (inputArea c.cpu).base).value < _
    rw [projected_word, saved_input c]
    exact c.inputReduced

theorem power_invocation_cpu {base : Address} (c : Invocation base) {trace : List InstructionObservation}
    (path : LinkedExecution (imageAt base) c.cpu trace (poweredEntry c.cpu)) :
    (powerInvocation c path).cpu = narrowedPower base c.cpu := rfl

end Crypto.BlsFpSqrt.ARM64.Standard
