import Proofs.BlsFp2Sqrt.ARMScalarOperands
import Proofs.BlsFp2Sqrt.ARMDispatch
import Proofs.BlsFp2Inverse.ARMInverse

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.HMACSHA256 (regionSlice_inside frame_base_end)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp2Inverse.ARM64 (InverseReady)

def inverseAnchor (base : Address) : Address := base - 176#64

theorem inverse_address (base : Address) :
    BlsFp2Inverse.ARM64.inverseAt (inverseAnchor base) = inverseAt base := by
  unfold inverseAnchor BlsFp2Inverse.ARM64.inverseAt BlsFp2Inverse.ARM64.operationAt inverseAt atDelta
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

def inverted : CallSite := ⟨376, .inverse, .work 1, .work 0, none, false⟩

private theorem parent_constants (base : Address) (p : Address)
    (inside : BlsFpInverse.ARM64.Standard.constantsMember (inverseAt base) p) :
    constantsMember base p := by
  unfold BlsFpInverse.ARM64.Standard.constantsMember BlsFpInverse.ARM64.Standard.oneArea BlsFpInverse.ARM64.Standard.modulusArea BlsFpInverse.ARM64.Standard.mulAt at inside
  rw [inverse_power, power_product] at inside
  rcases inside with exp | one | prime
  · exact .inr (.inr (.inl exp))
  · exact .inr (.inr (.inr (.inl one)))
  · exact .inr (.inr (.inr (.inr (.inl prime))))

private theorem parent_code (base : Address) (i : BlsFpInverse.ARM64.Standard.Image) :
    ∃ j, codeArea base j = BlsFpInverse.ARM64.Standard.codeArea (inverseAt base) i ∧
      imageAt base j = BlsFpInverse.ARM64.Standard.imageAt (inverseAt base) i := by
  cases i
  · exact ⟨.inverse, rfl, rfl⟩
  · refine ⟨.power, ?_, ?_⟩
    · change BlsFpPow.ARM64.Standard.wrapperArea (powerAt base) =
        BlsFpPow.ARM64.Standard.wrapperArea (BlsFpInverse.ARM64.Standard.powAt (inverseAt base))
      rw [inverse_power]
    · exact inverse_image base .power
  · refine ⟨.multiply, ?_, ?_⟩
    · change BlsFpMul.ARM64.StandardCall.imageRegion (nestedMulAt base) =
        BlsFpMul.ARM64.StandardCall.imageRegion (BlsFpInverse.ARM64.Standard.mulAt (inverseAt base))
      unfold BlsFpInverse.ARM64.Standard.mulAt
      rw [inverse_power, power_product]
    · exact inverse_image base .multiply

theorem inverse_ready {base : Address} (c : Invocation base) {s : State}
    (atChild : Entered base c.cpu s inverted) (ctx : Context base c.cpu s)
    (reduced : BlsFpInverse.ARM64.Standard.inputValue s < modulus) :
    InverseReady (inverseAnchor base) s := by
  have hi : BlsFpInverse.ARM64.Standard.inputArea s = slot c.cpu 1 := by
    change (⟨s.readReg64 .x0, 48⟩ : Region) = _
    rw [atChild.arg0]
    rfl
  have ho : BlsFpInverse.ARM64.Standard.outputArea s = slot c.cpu 0 := by
    change (⟨s.readReg64 .x1, 48⟩ : Region) = _
    rw [atChild.arg1 rfl]
    rfl
  have frameEq : BlsFpInverse.ARM64.Standard.frame s = nestedFrame s 1040 := rfl
  have inner (p : Address) (member : (BlsFpInverse.ARM64.Standard.frame s).Contains p) :
      (childArea c.cpu).Contains p :=
    nested_frame_inside c atChild.pointers 1040 (by decide) p (frameEq ▸ member)
  have childInFrame (p : Address) (member : (BlsFpInverse.ARM64.Standard.frame s).Contains p) :
      (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) (by change 0 + 1040 ≤ 1328; decide) p (inner p member)
  have exclusive (p : Address)
      (member : (BlsFpInverse.ARM64.Standard.scope (inverseAt base) s).exclusive p) :
      (scope base c.cpu).exclusive p := by
    rcases member with result | spill
    · exact .inr (slot_inside c 0 p (ho ▸ result))
    · exact .inr (childInFrame p spill)
  have beforeStack : s.sp.toNat + 288 = c.cpu.sp.toNat := by
    rw [atChild.pointers.work, work_base]
    exact frame_base_end _ 288 (by have := c.stackAvailable; unfold stackBytes at this; omega)
  have spAligned := work_aligned c atChild.pointers
  have aligned : s.sp.toNat % 8 = 0 := by
    have mask := congrArg BitVec.toNat (eq_of_beq spAligned)
    change s.sp.toNat &&& (2^4 - 1) = 0 at mask
    rw [Nat.and_two_pow_sub_one_eq_mod] at mask
    omega
  have alignSlot (i : Fin 4) : (slot c.cpu i).base.toNat % 8 = 0 := by
    have whereSlot : (slot c.cpu i).base = s.sp + BitVec.ofNat 64 (48 * i.val) :=
      (atChild.pointers.address (.work i)).symm
    rw [whereSlot, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
      Nat.add_mod, aligned, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    omega
  have inv := inverse_address base
  have fixed (r : Region) (valid : r.Valid) (size : r.bytes = 48)
      (allowed : ∀ p, r.Contains p → constantsMember base p) :
      BlsFpNeg.ARM64.readWords s.mem r.base = BlsFpNeg.ARM64.readWords c.cpu.mem r.base := by
    apply read_field_agree
    · change r.base.toNat + 48 ≤ 2^64
      rw [← size]
      exact valid
    · intro p hit
      apply ctx.constants
      apply allowed
      change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + r.bytes
      rw [size]
      exact hit
  have modBase : (BlsFpInverse.ARM64.Standard.modulusArea (inverseAt base)).base = (modulusArea base).base := by
    unfold BlsFpInverse.ARM64.Standard.modulusArea modulusArea BlsFpInverse.ARM64.Standard.mulAt
    rw [inverse_power, power_product]
  have oneBase : BlsFpInverse.ARM64.Standard.oneArea (inverseAt base) = oneArea base := by
    unfold BlsFpInverse.ARM64.Standard.oneArea oneArea
    rw [inverse_power]
  have modArea : BlsFpInverse.ARM64.Standard.modulusArea (inverseAt base) = modulusArea base := by
    unfold BlsFpInverse.ARM64.Standard.modulusArea modulusArea BlsFpInverse.ARM64.Standard.mulAt
    rw [inverse_power, power_product]
  refine {
    live := atChild.live
    pc := inv.symm ▸ atChild.pc
    alignedPC := ?_
    alignedSP := spAligned
    alignedReturn := atChild.linkAligned
    alignedInput := hi.symm ▸ alignSlot 1
    alignedOutput := ho.symm ▸ alignSlot 0
    alignedExponent := inv.symm ▸ c.inverseExponentAligned
    stackAvailable := by change 1040 ≤ s.sp.toNat; have := c.stackAvailable; unfold stackBytes at this; omega
    validInput := hi.symm ▸ slot_valid c 1
    validOutput := ho.symm ▸ slot_valid c 0
    validStack := frameEq.symm ▸ nested_frame_valid c atChild.pointers 1040 (by decide)
    validCode := ?_
    validExponent := inv.symm ▸ c.constantsValid.2.2.1
    validOne := inv.symm ▸ oneBase.symm ▸ c.constantsValid.2.2.2.1
    validModulus := inv.symm ▸ modArea.symm ▸ c.constantsValid.2.2.2.2
    apart := by rw [hi, ho]; exact slots_disjoint c (by decide)
    stackInput := fun p hit => child_slot_disjoint c 1 p ⟨inner p hit.1, hi ▸ hit.2⟩
    stackOutput := fun p hit => child_slot_disjoint c 0 p ⟨inner p hit.1, ho ▸ hit.2⟩
    noCodeWrite := ?_
    noConstantWrite := fun p hit h => c.constantsDisjoint p (exclusive p (inv ▸ hit)) (parent_constants base p (inv ▸ h))
    loaded := ?_
    readInput := fun p hit => ctx.read p (c.readStack p (slot_inside c 1 p (hi ▸ hit)))
    writeOutput := fun p hit => ctx.write p (c.writeStack p (slot_inside c 0 p (ho ▸ hit)))
    readStack := fun p hit => ctx.read p (c.readStack p (childInFrame p hit))
    writeStack := fun p hit => ctx.write p (c.writeStack p (childInFrame p hit))
    readConstants := fun p hit => ctx.read p (c.readConstants p (parent_constants base p (inv ▸ hit)))
    canonical := reduced
    exponentValue := ?_
    oneValue := ?_
    modulusValue := ?_
    inverseValue := ?_ }
  · rw [inv, inverseAt, atDelta, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),
      Nat.add_mod, c.alignedPC]
    decide
  · intro i
    rw [inv]
    obtain ⟨j, overlap, _⟩ := parent_code base i
    exact overlap ▸ c.codeValid j
  · intro p hit ⟨i, executable⟩
    obtain ⟨j, overlap, _⟩ := parent_code base i
    exact c.codeDisjoint p (exclusive p (inv ▸ hit)) ⟨j, overlap.symm ▸ (inv ▸ executable)⟩
  · intro i
    rw [inv]
    obtain ⟨j, _, same⟩ := parent_code base i
    exact same ▸ ctx.loaded j
  · rw [inv]
    change (BlsFpNeg.ARM64.readWords s.mem (inverseExponent base).base).value = _
    rw [fixed _ c.constantsValid.2.2.1 rfl (fun _ p => .inr (.inr (.inl p)))]
    exact c.inverseExponentValue
  · rw [inv, oneBase, fixed _ c.constantsValid.2.2.2.1 rfl (fun _ p => .inr (.inr (.inr (.inl p))))]
    exact c.oneValue
  · rw [inv, modBase]
    exact modulus_value c ctx
  · rw [inv, modBase]
    exact modulus_inverse c ctx

end Crypto.BlsFp2Sqrt.ARM64
