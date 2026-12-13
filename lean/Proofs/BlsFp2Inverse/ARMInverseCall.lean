import Proofs.BlsFp2Inverse.ARMInverse

namespace Crypto.BlsFp2Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside frame_base_end
  stackRegion_slice)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure CallContext {base : Address} (c : Invocation base) (entry : State) : Prop where
  loaded : ∀ i, (imageAt base i).CodeLoaded entry.mem
  read : ∀ p, c.cpu.mem.canRead p 1 = true → entry.mem.canRead p 1 = true
  write : ∀ p, c.cpu.mem.canWrite p 1 = true → entry.mem.canWrite p 1 = true
  const : ∀ p, constantsMember base p → entry.mem.cells p = c.cpu.mem.cells p

structure InverseEntry {base : Address} (c : Invocation base) (entry : State) : Prop where
  live : entry.status = .Running
  pc : entry.pc = inverseAt base
  stack : entry.sp = (layout c.cpu).temporary
  spAligned : entry.spAligned = true
  linkAligned : (entry.readReg64 .lr).toNat % 4 = 0
  input : entry.readReg64 .x0 = (layout c.cpu).output
  output : entry.readReg64 .x1 = (layout c.cpu).temporary
  canonical : Crypto.BlsFpInverse.ARM64.Standard.inputValue entry < modulus

private theorem inversePc_aligned {base : Address} (c : Invocation base) :
    (inverseAt base).toNat % 4 = 0 := by
  unfold inverseAt operationAt Operation.armDelta arm64InverseDelta
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, c.alignedPC]
  decide

theorem nested_inside {base : Address} (c : Invocation base) (p : Address)
    (inside : (nestedFrame c.cpu).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 0 + 1040 ≤ 1168; decide) p inside

private theorem map_child_code (base : Address) (i : Crypto.BlsFpInverse.ARM64.Standard.Image) :
    ∃ j, codeArea base j = Crypto.BlsFpInverse.ARM64.Standard.codeArea (inverseAt base) i ∧
      imageAt base j = Crypto.BlsFpInverse.ARM64.Standard.imageAt (inverseAt base) i := by
  cases i
  · exact ⟨.inverse, rfl, rfl⟩
  · exact ⟨.power, rfl, rfl⟩
  · refine ⟨.multiply, rfl, ?_⟩
    change Crypto.BlsFpMul.ARM64.StandardPublic.program (operationAt .multiply base) =
      Crypto.BlsFpMul.ARM64.StandardPublic.program (Crypto.BlsFpInverse.ARM64.Standard.mulAt (inverseAt base))
    rw [nested_product_address]

private theorem nested_slice (s : State) :
    nestedFrame s = ⟨(layout s).temporary - 1040#64, 1040⟩ := by
  unfold nestedFrame frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  simp only [stackBytes, Nat.sub_zero, layout]
  rw [BitVec.sub_sub]
  rfl

theorem inverse_ready {base : Address} (c : Invocation base) {entry : State}
    (here : InverseEntry c entry) (ctx : CallContext c entry) : InverseReady base entry := by
  let l := layout c.cpu
  have readAt : Crypto.BlsFpInverse.ARM64.Standard.inputArea entry = (Slot.output 0).area l := by
    change (⟨entry.readReg64 .x0, 48⟩ : Region) = (⟨l.output + 0#64, 48⟩ : Region)
    rw [here.input, BitVec.add_zero]
  have writeAt : Crypto.BlsFpInverse.ARM64.Standard.outputArea entry = (Slot.temporary 0).area l := by
    change (⟨entry.readReg64 .x1, 48⟩ : Region) = (⟨l.temporary + 0#64, 48⟩ : Region)
    rw [here.output, BitVec.add_zero]
  have stackAt : Crypto.BlsFpInverse.ARM64.Standard.frame entry = nestedFrame c.cpu := by
    rw [nested_slice]
    change (⟨entry.sp - 1040#64, 1040⟩ : Region) = _
    rw [here.stack]
  have value := valid_layout c
  have inOutput (p : Address) (inside : (Crypto.BlsFpInverse.ARM64.Standard.inputArea entry).Contains p) :
      (outputArea l).Contains p := by
    rw [readAt] at inside
    exact regionSlice_inside _ _ _ c.validOutput (by change 48 ≤ 96; decide) p inside
  have inLocal (p : Address) (inside : (Crypto.BlsFpInverse.ARM64.Standard.outputArea entry).Contains p) :
      (temporaryArea l).Contains p := by
    rw [writeAt] at inside
    exact regionSlice_inside _ _ _ value.temporary (by change 48 ≤ 96; decide) p inside
  have inOuter (p : Address) (inside : (Crypto.BlsFpInverse.ARM64.Standard.frame entry).Contains p) : (frame c.cpu).Contains p :=
    nested_inside c p (stackAt ▸ inside)
  have narrower (p : Address) (inside : (Crypto.BlsFpInverse.ARM64.Standard.scope (inverseAt base) entry).exclusive p) :
      (scope base c.cpu).exclusive p := by
    rcases inside with output | stack
    · exact .inr (temporary_inside c p (inLocal p output))
    · exact .inr (inOuter p stack)
  have rest : (layout c.cpu).temporary.toNat + 128 = c.cpu.sp.toNat :=
    frame_base_end c.cpu.sp 128 (by have := c.stackAvailable; unfold stackBytes at this; omega)
  have spFits : 1040 ≤ entry.sp.toNat := by
    rw [here.stack]
    have := c.stackAvailable
    unfold stackBytes at this
    omega
  have spAligned : (layout c.cpu).temporary.toNat % 8 = 0 := by
    have aligned := congrArg BitVec.toNat (eq_of_beq here.spAligned)
    change entry.sp.toNat &&& (2^4 - 1) = 0 at aligned
    rw [Nat.and_two_pow_sub_one_eq_mod, here.stack] at aligned
    omega
  refine {
    live := here.live
    pc := here.pc
    alignedPC := inversePc_aligned c
    alignedSP := here.spAligned
    alignedReturn := here.linkAligned
    alignedInput := ?_
    alignedOutput := ?_
    alignedExponent := c.exponentAligned
    stackAvailable := spFits
    validInput := readAt.symm ▸ slot_valid value _ (by decide)
    validOutput := writeAt.symm ▸ slot_valid value _ (by decide)
    validStack := stackAt.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by change 1040 ≤ 1168; decide)
    validCode := ?_
    validExponent := c.exponentValid
    validOne := c.oneValid
    validModulus := c.modulusValid
    apart := ?_
    stackInput := fun p h => c.outputStack p ⟨inOutput p h.2, inOuter p h.1⟩
    stackOutput := fun p h => nested_temporary_apart c p ⟨stackAt ▸ h.1, inLocal p h.2⟩
    noCodeWrite := ?_
    noConstantWrite := fun p h member => c.noConstantWrite p (narrower p h) (.inl member)
    loaded := ?_
    readInput := fun p h => ctx.read p (c.readOutput p (inOutput p h))
    writeOutput := fun p h => ctx.write p (c.writeStack p (temporary_inside c p (inLocal p h)))
    readStack := fun p h => ctx.read p (c.readStack p (inOuter p h))
    writeStack := fun p h => ctx.write p (c.writeStack p (inOuter p h))
    readConstants := fun p h => ctx.read p (c.readConstants p (.inl h))
    canonical := here.canonical
    exponentValue := ?_
    oneValue := ?_
    modulusValue := ?_
    inverseValue := ?_ }
  · change (entry.readReg64 .x0).toNat % 8 = 0
    rw [here.input]
    exact c.alignedOutput
  · change (entry.readReg64 .x1).toNat % 8 = 0
    rw [here.output]
    exact spAligned
  · intro i
    obtain ⟨j, same, _⟩ := map_child_code base i
    rw [← same]
    exact c.validCode j
  · rw [readAt, writeAt]
    exact slots_apart value _ _ (by decide) (by decide) (by decide)
  · intro p h member
    obtain ⟨i, present⟩ := member
    obtain ⟨j, bounds, _⟩ := map_child_code base i
    exact c.noCodeWrite p (narrower p h) ⟨j, bounds.symm ▸ present⟩
  · intro i
    obtain ⟨j, _, eq⟩ := map_child_code base i
    exact eq ▸ ctx.loaded j
  · have same := read_field_agree _ c.exponentValid (fun p h => ctx.const p (.inl (.inl h)))
    exact (congrArg Words.value same).trans c.exponentValue
  · have same := read_field_agree _ c.oneValid (fun p h => ctx.const p (.inl (.inr (.inl h))))
    exact (congrArg Words.value same).trans c.oneValue
  · have valid : (⟨(Crypto.BlsFpInverse.ARM64.Standard.modulusArea (inverseAt base)).base, 48⟩ : Region).Valid := by
      have h := c.modulusValid
      change (Crypto.BlsFpInverse.ARM64.Standard.modulusArea (inverseAt base)).base.toNat + 56 ≤ 2^64 at h
      change (Crypto.BlsFpInverse.ARM64.Standard.modulusArea (inverseAt base)).base.toNat + 48 ≤ 2^64
      omega
    have same := read_field_agree _ valid (fun p h => ctx.const p (.inl (.inr (.inr (by
      change _ ≤ p.toNat ∧ p.toNat < (Crypto.BlsFpInverse.ARM64.Standard.modulusArea (inverseAt base)).base.toNat + 56
      change _ ≤ p.toNat ∧ p.toNat < (Crypto.BlsFpInverse.ARM64.Standard.modulusArea (inverseAt base)).base.toNat + 48 at h
      exact ⟨h.1, by have := h.2; omega⟩)))))
    exact same.trans c.modulusValue
  · rw [read64_eq_of_cells _ (fun i => ctx.const _ (.inl (.inr (.inr ?_)))), c.inverseValue]
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.modulusValid _ (by have := i.isLt; change 48 + i.val < 56; omega)

end Crypto.BlsFp2Inverse.ARM64
