import Proofs.BlsFpSqrt.ARMStandardSquareRights
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpMul.ARM64 (tableInput frameAddress)
open Crypto.BlsFpMul.ARM64.StandardCall (fieldRegion stackRegion resultAddr leftAddr rightAddr imageRegion modulusRegion mulScope)
open Crypto.HMACSHA256 (regionSlices_disjoint)

noncomputable def squareInvocation {base : Address} (c : Invocation base) {s : State} (pow : Powered c s)
    {events : List InstructionObservation} (walk : LinkedExecution (imageAt base) c.cpu events (squareEntry s)) :
    Crypto.BlsFpMul.ARM64.StandardCall.Invocation (mulAt base) := by
  have vr := (square_view_result base s).trans (square_output_region c pow)
  have vl := (square_view_left base s).trans (square_left_region c pow)
  have vright := (square_view_right base s).trans (square_right_region c pow)
  have vs := (square_view_stack base s).trans (square_stack_region c pow)
  have codeExtent := c.codeValid .multiply
  have outValid := (stack_subset c 992 48 (by decide)).1
  have inValid := (stack_subset c 944 48 (by decide)).1
  have spValid := (stack_subset c 912 32 (by decide)).1
  have insideOut := (stack_subset c 992 48 (by decide)).2
  have insideSp := (stack_subset c 912 32 (by decide)).2
  have squareNoCode : (squareArea c.cpu).Disjoint (imageRegion (mulAt base)) := by
    intro p h
    exact c.codeDisjoint p (.inr (insideOut p h.1)) ⟨.multiply, h.2⟩
  have spillNoCode : (squareSpill c.cpu).Disjoint (imageRegion (mulAt base)) := by
    intro p h
    exact c.codeDisjoint p (.inr (insideSp p h.1)) ⟨.multiply, h.2⟩
  have squareNoConst : (squareArea c.cpu).Disjoint (modulusArea base) := by
    intro p h
    exact c.constantsDisjoint p (.inr (insideOut p h.1)) (.inr (.inr h.2))
  have spillNoConst : (squareSpill c.cpu).Disjoint (modulusArea base) := by
    intro p h
    exact c.constantsDisjoint p (.inr (insideSp p h.1)) (.inr (.inr h.2))
  have candidateAligned : (candidateArea c.cpu).base.toNat % 8 = 0 := by
    rw [candidate_base]; exact candidate_word_aligned c
  refine {
    cpu := narrowedSquare base s
    pc := ?_
    live := ?_
    codeLoaded := square_code c walk
    codeExtent := codeExtent
    constantsExtent := c.modulusValid
    constantsMatch := ?_
    inverseMatch := ?_
    valid := ?_
    resultExtent := vr ▸ outValid
    leftExtent := vl ▸ inValid
    rightExtent := vright ▸ inValid
    stackExtent := vs ▸ spValid
    codeDisjoint := ?_
    constantsDisjoint := ?_
    leftDisjoint := ?_
    rightDisjoint := ?_
    stackCode := ?_
    stackConstants := ?_
    stackLeft := ?_
    stackRight := ?_
    stackOutput := ?_
    alignedResult := ?_
    alignedLeft := ?_
    alignedRight := ?_
    alignedStack := ?_
    alignedReturn := ?_
    readLeft := ?_
    readRight := ?_
    readConstants := ?_
    writeResult := ?_
    readStack := ?_
    writeStack := ?_
    permissions := square_scoped base s }
  · exact (view_pc _ _).trans (square_entry s pow.pc).pc
  · exact (view_live _ _).trans ((square_entry s pow.pc).live.trans pow.live)
  · change readWords (view (squareScope base s) (squareEntry s)).mem (modulusArea base).base = _
    rw [view_mem, mask_word]
    exact square_modulus c pow
  · change (view (squareScope base s) (squareEntry s)).mem.read64 ((modulusArea base).base + 48#64) = _
    rw [view_mem, Crypto.BlsFpSqrt.ARM64.Restricted.restricted_read64]
    exact square_inverse c pow
  · change (readWords (view (squareScope base s) (squareEntry s)).mem (rightAddr (view (squareScope base s) (squareEntry s)))).value < _
    unfold rightAddr
    rw [view_reg, (square_pointers c pow).2.2, view_mem, mask_word, (square_entry s pow.pc).memory, pow.value]
    exact fromFp_canonical _
  · rw [vr]; exact squareNoCode
  · rw [vr]; exact squareNoConst
  · rw [vr, vl]; exact fun p h => square_candidate_disjoint c p h.symm
  · rw [vr, vright]; exact fun p h => square_candidate_disjoint c p h.symm
  · rw [vs]; exact spillNoCode
  · rw [vs]; exact spillNoConst
  · rw [vs, vl]; exact square_spill_candidate c
  · rw [vs, vright]; exact square_spill_candidate c
  · rw [vs, vr]; exact square_spill_output c
  · exact (congrArg (fun r : Region => r.base.toNat % 8) vr).trans (square_aligned c)
  · exact (congrArg (fun r : Region => r.base.toNat % 8) vl).trans candidateAligned
  · exact (congrArg (fun r : Region => r.base.toNat % 8) vright).trans candidateAligned
  · change (frameAddress (view (squareScope base s) (squareEntry s)) &&& 15#64) = 0#64
    rw [show frameAddress (view (squareScope base s) (squareEntry s)) = frameAddress (squareEntry s) from rfl]
    exact stack_alignment c pow
  · change ((view (squareScope base s) (squareEntry s)).readReg64 .lr).toNat % 4 = 0
    rw [view_reg, (square_entry s pow.pc).link, BitVec.toNat_add,
      Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64), Nat.add_mod, c.alignedPC]
    rfl
  · intro p hit
    have source : (candidateArea c.cpu).Contains p := vl ▸ hit
    apply square_read c walk p
    · apply Or.inl; right; right
      refine ⟨Or.inl ((square_left_region c pow).symm ▸ source), ?_⟩
      intro out
      exact square_candidate_disjoint c p ⟨source, square_output_region c pow ▸ out⟩
    · exact c.readStack p (candidate_inside c source)
  · intro p hit
    have source : (candidateArea c.cpu).Contains p := vright ▸ hit
    apply square_read c walk p
    · apply Or.inl; right; right
      refine ⟨Or.inr ((square_right_region c pow).symm ▸ source), ?_⟩
      intro out
      exact square_candidate_disjoint c p ⟨source, square_output_region c pow ▸ out⟩
    · exact c.readStack p (candidate_inside c source)
  · intro p hit
    apply square_read c walk p (.inl (.inr (.inl hit)))
    exact c.readConstants p (.inr (.inr hit))
  · intro p hit
    have out : (squareArea c.cpu).Contains p := vr ▸ hit
    apply square_write c walk p (.inl ((square_output_region c pow).symm ▸ out))
    exact c.writeStack p (insideOut p out)
  · intro p hit
    have sp : (squareSpill c.cpu).Contains p := vs ▸ hit
    apply square_read c walk p (.inr (.inr ((square_stack_region c pow).symm ▸ sp)))
    exact c.readStack p (insideSp p sp)
  · intro p hit
    have sp : (squareSpill c.cpu).Contains p := vs ▸ hit
    apply square_write c walk p (.inr ((square_stack_region c pow).symm ▸ sp))
    exact c.writeStack p (insideSp p sp)
end Crypto.BlsFpSqrt.ARM64.Standard
