import Proofs.BlsG2Affine.ARMContext
import Proofs.BlsFp2Inverse.ARMPaired
import Proofs.BlsFp6Inverse.Coefficient

namespace Crypto.BlsG2Affine.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.HMACSHA256 (frame_base_end)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

private abbrev InvInvocation := Crypto.BlsFp2Inverse.ARM64.Invocation

def inverseSite : Site := ⟨.temporary 0, .inverse (.input 2)⟩

private theorem inverse_pc_aligned {base : Address} (c : Invocation base) :
    (inverseBase base).toNat % 4 = 0 := by
  unfold inverseBase childBase
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, c.alignedPC]
  decide

private theorem narrowed {base : Address} (c : Invocation base) {s : State}
    (out : Crypto.BlsFp2Inverse.outputArea (Crypto.BlsFp2Inverse.ARM64.layout s) =
      (Operand.temporary 0).area (layout c.cpu))
    (nested : Crypto.BlsFp2Inverse.ARM64.frame s = (layout c.cpu).child) {p : Address}
    (h : (Crypto.BlsFp2Inverse.ARM64.scope (inverseBase base) s).exclusive p) :
    (scope base c.cpu).exclusive p := by
  rcases h with result | stack
  · rw [out] at result
    exact .inr (work_inside c p (Operand.inside (valid_layout c) result))
  · exact .inr (child_inside c p (nested ▸ stack))

theorem constant_fields {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) :
    let p := Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base)
    let exponent := Crypto.BlsFpInverse.ARM64.Standard.exponentArea p
    let one := Crypto.BlsFpInverse.ARM64.Standard.oneArea p
    let pool := Crypto.BlsFpInverse.ARM64.Standard.modulusArea p
    Crypto.BlsFpNeg.ARM64.readWords s.mem exponent.base =
      Crypto.BlsFpNeg.ARM64.readWords c.cpu.mem exponent.base ∧
    Crypto.BlsFpNeg.ARM64.readWords s.mem one.base =
      Crypto.BlsFpNeg.ARM64.readWords c.cpu.mem one.base ∧
    Crypto.BlsFpNeg.ARM64.readWords s.mem pool.base =
      Crypto.BlsFpNeg.ARM64.readWords c.cpu.mem pool.base ∧
    s.mem.read64 (pool.base + 48#64) = c.cpu.mem.read64 (pool.base + 48#64) := by
  dsimp only
  let pool := Crypto.BlsFpInverse.ARM64.Standard.modulusArea
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (inverseBase base))
  refine ⟨read_field_agree _ c.exponentValid (fun p h => ctx.constants p (.inl (.inl (.inl h)))),
    read_field_agree _ c.oneValid (fun p h => ctx.constants p (.inl (.inl (.inr (.inl h))))), ?_, ?_⟩
  · have valid : (⟨pool.base, 48⟩ : Region).Valid := by
      have h := c.modulusValid
      change pool.base.toNat + 56 ≤ 2^64 at h
      change pool.base.toNat + 48 ≤ 2^64
      omega
    apply read_field_agree _ valid
    intro p h
    apply ctx.constants p ∘ Or.inl ∘ Or.inl ∘ Or.inr ∘ Or.inr
    change pool.base.toNat ≤ p.toNat ∧ p.toNat < pool.base.toNat + 56
    change pool.base.toNat ≤ p.toNat ∧ p.toNat < pool.base.toNat + 48 at h
    exact ⟨h.1, by have := h.2; omega⟩
  · apply read64_eq_of_cells _
    intro i
    apply ctx.constants _ ∘ Or.inl ∘ Or.inl ∘ Or.inr ∘ Or.inr
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.modulusValid _ (by
      have := i.isLt
      change 48 + i.val < 56
      omega)

set_option maxHeartbeats 2500000 in
noncomputable def inverse_invocation {base : Address} (c : Invocation base) {s : State} {offset : Nat}
    (entry : Entered base c.cpu s inverseSite offset) (ctx : Context base c.cpu s)
    (canonical : reduced (read (layout c.cpu) s.mem (.input 2))) :
    InvInvocation (inverseBase base) := by
  let l := layout c.cpu
  have input := entry.argument0 (.input 2) rfl
  have output := entry.argument1 (.temporary 0) rfl
  have reads : Crypto.BlsFp2Inverse.inputArea (Crypto.BlsFp2Inverse.ARM64.layout s) = (Operand.input 2).area l := by
    change (⟨s.readReg64 .x0, 96⟩ : Region) = _
    rw [input]
    rfl
  have writes : Crypto.BlsFp2Inverse.outputArea (Crypto.BlsFp2Inverse.ARM64.layout s) = (Operand.temporary 0).area l := by
    change (⟨s.readReg64 .x1, 96⟩ : Region) = _
    rw [output]
    rfl
  have nested : Crypto.BlsFp2Inverse.ARM64.frame s = l.child := by
    rw [nested_frame]
    change (⟨s.sp - 1168#64, 1168⟩ : Region) = _
    rw [entry.pointers.work]
  have valid := valid_layout c
  have fit : 1168 ≤ s.sp.toNat := by
    rw [entry.pointers.work]
    have total := c.stackAvailable
    have endpoint := frame_base_end c.cpu.sp 384 (by unfold stackBytes at total; omega)
    change 1168 ≤ (c.cpu.sp - 384#64).toNat
    unfold stackBytes at total
    omega
  have constants := constant_fields c ctx
  refine {
    cpu := s
    pc := entry.pc
    live := entry.live
    alignedPC := inverse_pc_aligned c
    alignedSP := work_aligned c entry.pointers
    alignedReturn := entry.linkAligned
    alignedInput := ?_
    alignedOutput := ?_
    stackAvailable := fit
    validInput := reads.symm ▸ Operand.valid valid (.input 2)
    validOutput := writes.symm ▸ Operand.valid valid (.temporary 0)
    inputOutput := ?_
    inputStack := ?_
    outputStack := ?_
    validCode := fun i => c.validCode (.inverse i)
    loaded := fun i => ctx.loaded (.inverse i)
    exponentValid := c.exponentValid
    exponentAligned := c.exponentAligned
    oneValid := c.oneValid
    modulusValid := c.modulusValid
    addConstantsValid := c.inverseAddValid
    negateConstantsValid := c.inverseNegateValid
    noCodeWrite := fun p h ⟨i, hit⟩ => c.noCodeWrite p (narrowed c writes nested h) ⟨.inverse i, hit⟩
    noConstantWrite := fun p h hit => c.noConstantWrite p (narrowed c writes nested h) (.inl hit)
    readInput := fun p h => ctx.readOperand c (.input 2) (by decide) p (reads ▸ h)
    readOutput := fun p h => ctx.readOperand c (.temporary 0) (by decide) p (writes ▸ h)
    writeOutput := fun p h => ctx.writeOperand c (.temporary 0) (by decide) p (writes ▸ h)
    readStack := fun p h => ctx.read p (c.readStack p (child_inside c p (nested ▸ h)))
    writeStack := fun p h => ctx.write p (c.writeStack p (child_inside c p (nested ▸ h)))
    readConstants := fun p h => ctx.read p (c.readConstants p (.inl h))
    canonical := ?_
    exponentValue := (congrArg Words.value constants.1).trans c.exponentValue
    oneValue := (congrArg Words.value constants.2.1).trans c.oneValue
    modulusValue := constants.2.2.1.trans c.modulusValue
    addConstantsValue := (read_field_agree _ c.inverseAddValid
      (fun p h => ctx.constants p (.inl (.inr (.inl h))))).trans c.inverseAddValue
    negateConstantsValue := (read_field_agree _ c.inverseNegateValid
      (fun p h => ctx.constants p (.inl (.inr (.inr h))))).trans c.inverseNegateValue
    inverseValue := constants.2.2.2.trans c.inverseValue }
  · change (s.readReg64 .x0).toNat % 8 = 0
    rw [input]
    exact address_aligned c (.input 2)
  · change (s.readReg64 .x1).toNat % 8 = 0
    rw [output]
    exact address_aligned c (.temporary 0)
  · rw [reads, writes]
    exact Operand.disjoint valid (by decide)
  · rw [reads, nested]
    exact fun p ⟨member, stack⟩ => Operand.outsideChild valid member stack
  · rw [writes, nested]
    exact fun p ⟨member, stack⟩ => Operand.outsideChild valid member stack
  · change (Crypto.BlsFp2Mul.coeffs s.mem (s.readReg64 .x0)).canonical
    rw [input]
    exact canonical

theorem inverse_cpu {base : Address} (c : Invocation base) {s : State} {offset}
    (entry : Entered base c.cpu s inverseSite offset) (ctx : Context base c.cpu s)
    (canon : reduced (read (layout c.cpu) s.mem (.input 2))) :
    (inverse_invocation c entry ctx canon).cpu = s := rfl

set_option maxHeartbeats 2500000 in
private theorem child_result {base : Address} (c : Invocation base) {s out : State} {offset events}
    (entry : Entered base c.cpu s inverseSite offset) (ctx : Context base c.cpu s)
    (canon : reduced (read (layout c.cpu) s.mem (.input 2)))
    (path : Crypto.ARM64.Linked.LinkedExecution (Crypto.BlsFp2Inverse.ARM64.imageAt (inverseBase base))
      s events out)
    (returned : Crypto.BlsFp2Inverse.ARM64.SerialResult (inverse_invocation c entry ctx canon) out) :
    ChildResult base c.cpu s out inverseSite events := by
  have input := entry.argument0 (.input 2) rfl
  have output := entry.argument1 (.temporary 0) rfl
  have nested : Crypto.BlsFp2Inverse.ARM64.frame s = (layout c.cpu).child := by
    rw [nested_frame]
    change (⟨s.sp - 1168#64, 1168⟩ : Region) = _
    rw [entry.pointers.work]
  have kept (p : Address) (stack : ¬(layout c.cpu).child.Contains p)
      (slot : ¬((Operand.temporary 0).area (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    have outside := returned.frame p
    rw [inverse_cpu, nested] at outside
    apply outside stack
    change ¬(⟨s.readReg64 .x1, 96⟩ : Region).Contains p
    rw [output]
    exact slot
  have numeric : read (layout c.cpu) out.mem inverseSite.output =
      Operation.evaluate (read (layout c.cpu) s.mem) inverseSite.operation := by
    have value := returned.value
    rw [inverse_cpu] at value
    unfold Crypto.BlsFp2Inverse.ARM64.outputValue Crypto.BlsFp2Inverse.ARM64.inputValue
      Crypto.BlsFp2Inverse.ARM64.layout at value
    change (Crypto.BlsFp2Mul.coeffs out.mem (s.readReg64 .x1)).values =
      Crypto.BlsFp2Inverse.reference (Crypto.BlsFp2Mul.coeffs s.mem (s.readReg64 .x0)).bytes at value
    rw [input, output] at value
    let x := Crypto.BlsFp2Mul.coeffs s.mem ((Operand.input 2).address (layout c.cpu))
    change (Crypto.BlsFp2Mul.coeffs out.mem ((Operand.temporary 0).address (layout c.cpu))).values = invert x.values
    rw [show invert x.values = Crypto.BlsFp2Inverse.reference x.bytes from Crypto.BlsFp6Inverse.invert_agrees x canon]
    exact value
  refine ⟨embed_inverse path, ⟨numeric, numeric, ?_⟩, kept, returned.returns, returned.live, returned.stack,
    Crypto.BlsFp6Mul.ARM64.ModeledCPUABI.register_frame returned.abi⟩
  · intro op other _
    exact read_kept (valid_layout c) (Ne.symm other) kept

set_option maxHeartbeats 3500000 in
theorem inverse_pair {base : Address} (c d : Invocation base) {s t : State} {offset}
    (left : Entered base c.cpu s inverseSite offset) (right : Entered base d.cpu t inverseSite offset)
    (ctxL : Context base c.cpu s) (ctxR : Context base d.cpu t)
    (canonL : reduced (read (layout c.cpu) s.mem (.input 2)))
    (canonR : reduced (read (layout d.cpu) t.mem (.input 2)))
    (sameLayout : layout c.cpu = layout d.cpu) :
    ∃ outL outR events, events.length ≤ Crypto.BlsFp2Inverse.ARM64.instructionBound ∧
      ChildResult base c.cpu s outL inverseSite events ∧ ChildResult base d.cpu t outR inverseSite events := by
  have same : Crypto.BlsFp2Inverse.ARM64.SamePublic s t := by
    refine ⟨?_, ?_, ?_, left.link.trans right.link.symm⟩
    · rw [left.pointers.work, right.pointers.work, sameLayout]
    · rw [left.argument0 (.input 2) rfl, right.argument0 (.input 2) rfl, sameLayout]
    · rw [left.argument1 (.temporary 0) rfl, right.argument1 (.temporary 0) rfl, sameLayout]
  obtain ⟨outL, outR, events, bound, walkL, walkR, resultL, resultR⟩ :=
    Crypto.BlsFp2Inverse.ARM64.paired (inverse_invocation c left ctxL canonL)
      (inverse_invocation d right ctxR canonR) same
  exact ⟨outL, outR, events, bound, child_result c left ctxL canonL walkL resultL,
    child_result d right ctxR canonR walkR resultR⟩

end Crypto.BlsG2Affine.ARM64
