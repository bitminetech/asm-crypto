import Proofs.BlsFp12Inverse.ARMContext
import Proofs.BlsFp6Inverse.ARMPaired

namespace Crypto.BlsFp12Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Inverse.ARM64 (childBase)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp12Mul (decode_canonical)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.HMACSHA256 (frame_base_end)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

private abbrev InvInvocation := BlsFp6Inverse.ARM64.Invocation

def inverseSite : Site := ⟨.scratch 1, .inverse (.scratch 0)⟩

private theorem inverse_pc_aligned {base : Address} (c : Invocation base) :
    (inverseBase base).toNat % 4 = 0 := by
  unfold inverseBase childBase
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, c.alignedPC]
  decide

private theorem input_address {base : Address} {s origin : State} {offset}
    (entry : Entered base origin s inverseSite offset) :
    s.readReg64 .x0 = (layout origin).address .scratch 0 :=
  entry.argument0 (.source (.scratch 0)) rfl

private theorem output_address {base : Address} {s origin : State} {offset}
    (entry : Entered base origin s inverseSite offset) :
    s.readReg64 .x1 = (layout origin).address .scratch 1 :=
  entry.argument1 (.target (.scratch 1)) rfl

private theorem nested_frame_eq {base : Address} {s origin : State} {offset}
    (entry : Entered base origin s inverseSite offset) :
    BlsFp6Inverse.ARM64.frame s = (layout origin).child := by
  rw [nested_frame]
  change (⟨s.sp - 1744#64, 1744⟩ : Region) = _
  rw [entry.pointers.work]
  rfl

private theorem inverse_constants {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) :
    let exponent := BlsFpInverse.ARM64.Standard.exponentArea (fpInverseBase base)
    let one := BlsFpInverse.ARM64.Standard.oneArea (fpInverseBase base)
    let pool := BlsFpInverse.ARM64.Standard.modulusArea (fpInverseBase base)
    readWords s.mem exponent.base = readWords c.cpu.mem exponent.base ∧
    readWords s.mem one.base = readWords c.cpu.mem one.base ∧
    readWords s.mem pool.base = readWords c.cpu.mem pool.base ∧
    s.mem.read64 (pool.base + 48#64) = c.cpu.mem.read64 (pool.base + 48#64) := by
  dsimp only
  let pool := BlsFpInverse.ARM64.Standard.modulusArea (fpInverseBase base)
  refine ⟨read_field_agree _ c.validExponent (fun p h => ctx.constants p (.inl (.inl (.inl (.inl h))))),
    read_field_agree _ c.validOne (fun p h => ctx.constants p (.inl (.inl (.inl (.inr (.inl h)))))), ?_, ?_⟩
  · have valid : (⟨pool.base, 48⟩ : Region).Valid := by
      have h := c.validModulus
      change pool.base.toNat + 56 ≤ 2^64 at h
      change pool.base.toNat + 48 ≤ 2^64
      omega
    apply read_field_agree _ valid
    intro p h
    apply ctx.constants p ∘ Or.inl ∘ Or.inl ∘ Or.inl ∘ Or.inr ∘ Or.inr
    change pool.base.toNat ≤ p.toNat ∧ p.toNat < pool.base.toNat + 56
    change pool.base.toNat ≤ p.toNat ∧ p.toNat < pool.base.toNat + 48 at h
    exact ⟨h.1, by have := h.2; omega⟩
  · apply read64_eq_of_cells _
    intro i
    apply ctx.constants _ ∘ Or.inl ∘ Or.inl ∘ Or.inl ∘ Or.inr ∘ Or.inr
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.validModulus _ (by
      have := i.isLt
      change 48 + i.val < 56
      omega)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
noncomputable def inverse_invocation {base : Address} (c : Invocation base) {s : State} {offset : Nat}
    (entry : Entered base c.cpu s inverseSite offset) (ctx : Context base c.cpu s)
    (canonical : (coefficients (layout c.cpu) s.mem .scratch 0).canonical) :
    InvInvocation (inverseBase base) := by
  let l := layout c.cpu
  have input := input_address entry
  have output := output_address entry
  have reads : BlsFp6Inverse.ARM64.inputArea s = l.field .scratch 0 := by
    change (⟨s.readReg64 .x0, 288⟩ : Region) = _
    rw [input]
    rfl
  have writes : BlsFp6Inverse.ARM64.outputArea s = l.field .scratch 1 := by
    change (⟨s.readReg64 .x1, 288⟩ : Region) = _
    rw [output]
    rfl
  have nested := nested_frame_eq entry
  have valid := valid_layout c
  have fit : 1744 ≤ s.sp.toNat := by
    rw [entry.pointers.work]
    have total := c.stackAvailable
    have endpoint := frame_base_end c.cpu.sp 672 (by unfold stackBytes at total; omega)
    change 1744 ≤ (c.cpu.sp - 672#64).toNat
    unfold stackBytes at total
    omega
  have reduced := inverse_constants c ctx
  have narrow (p : Address) (h : (BlsFp6Inverse.ARM64.scope (inverseBase base) s).exclusive p) :
      (scope base c.cpu).exclusive p :=
    h.elim (fun out => writable c (.scratch 1) p (writes ▸ out))
      (fun stack => .inr (child_inside c p (nested ▸ stack)))
  have square := BlsFp2Mul.ARM64.readWords_of_cells _ _ c.validInverseSquare
    (fun p held => ctx.constants p (.inl (.inr (.inl held))))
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
    validInput := reads.symm ▸ field_valid valid .scratch 0
    validOutput := writes.symm ▸ field_valid valid .scratch 1
    inputOutput := by rw [reads, writes]; exact fields_disjoint valid (.inr (by decide))
    inputStack := ?_
    outputStack := ?_
    validCode := fun i => c.validCode (.inverse i)
    loaded := fun i => ctx.loaded (.inverse i)
    alignedBase := aligned_child c arm64InverseDelta (by decide +kernel)
    poolValid := c.validPool .inverseProduct
    squarePoolValid := fun op => c.validPool (.inverse op)
    squarePoolAligned := fun op => c.alignedPool (.inverse op)
    squareModuli := fun op => ctx.modulus c (.inverse op)
    squareInverse := (ctx.word c (.inverse .multiply) rfl).trans c.constantValues.squareWord
    poolModulus := ctx.modulus c .inverseProduct
    poolInverse := (ctx.word c .inverseProduct rfl).trans c.constantValues.inverseProductWord
    addConstantsValid := c.validPool .inverseAdd
    negateConstantsValid := c.validPool .inverseNegate
    addConstantsValue := ctx.modulus c .inverseAdd
    negateConstantsValue := ctx.modulus c .inverseNegate
    validSquare := c.validInverseSquare
    exponentValid := c.validExponent
    exponentAligned := c.alignedExponent
    oneValid := c.validOne
    modulusValid := c.validModulus
    noCodeWrite := fun p h ⟨i, hit⟩ => c.noCodeWrite p (narrow p h) ⟨.inverse i, hit⟩
    noConstantWrite := fun p h hit => c.noConstantWrite p (narrow p h) (.inl hit)
    readInput := fun p h => read_operand c ctx (.scratch 0) p (reads ▸ h)
    readOutput := fun p h => read_operand c ctx (.scratch 1) p (writes ▸ h)
    writeOutput := fun p h => write_destination c ctx (.scratch 1) p (writes ▸ h)
    readStack := fun p h => ctx.read p (c.readStack p (child_inside c p (nested ▸ h)))
    writeStack := fun p h => ctx.write p (c.writeStack p (child_inside c p (nested ▸ h)))
    readConstants := fun p h => ctx.read p (c.readConstants p (.inl h))
    canonical := ?_
    exponentValue := (congrArg Words.value reduced.1).trans c.constantValues.inverseExponent
    oneValue := (congrArg Words.value reduced.2.1).trans c.constantValues.inverseOne
    modulusValue := reduced.2.2.1.trans c.constantValues.inverseModulus
    inverseValue := reduced.2.2.2.trans c.constantValues.inverseWord
    squareValue := (congrArg Crypto.Kzg.FrMul.pack square).trans c.constantValues.inverseSquare }
  · change (s.readReg64 .x0).toNat % 8 = 0
    rw [input]
    exact address_aligned c (.source (.scratch 0))
  · change (s.readReg64 .x1).toNat % 8 = 0
    rw [output]
    exact address_aligned c (.target (.scratch 1))
  · rw [reads, nested]
    exact fun p h => valid.childApart .scratch p ⟨h.2, field_inside valid .scratch 0 p h.1⟩
  · rw [writes, nested]
    exact fun p h => valid.childApart .scratch p ⟨h.2, field_inside valid .scratch 1 p h.1⟩
  · change BlsFp6Mul.canonical (readFp6 s.mem (s.readReg64 .x0)).bytes
    rw [input]
    exact (decode_canonical _).mpr canonical

theorem inverse_cpu {base : Address} (c : Invocation base) {s : State} {offset}
    (entry : Entered base c.cpu s inverseSite offset) (ctx : Context base c.cpu s)
    (canon : (coefficients (layout c.cpu) s.mem .scratch 0).canonical) :
    (inverse_invocation c entry ctx canon).cpu = s := rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem child_result {base : Address} (c : Invocation base) {s out : State} {offset events}
    (entry : Entered base c.cpu s inverseSite offset) (ctx : Context base c.cpu s)
    (canon : (coefficients (layout c.cpu) s.mem .scratch 0).canonical)
    (path : Crypto.ARM64.Linked.LinkedExecution (BlsFp6Inverse.ARM64.imageAt (inverseBase base))
      s events out)
    (returned : BlsFp6Inverse.ARM64.SerialResult (inverse_invocation c entry ctx canon) out) :
    ChildResult base c.cpu s out inverseSite events := by
  refine ⟨embed_inverse path, ⟨?_, ?_⟩, returned.returns, returned.live, returned.abi.stack,
    BlsFp6Mul.ARM64.ModeledCPUABI.register_frame returned.abi⟩
  · have value := returned.value
    rw [inverse_cpu] at value
    change (readFp6 out.mem (s.readReg64 .x1)).values =
      BlsFp6Inverse.reference (readFp6 s.mem (s.readReg64 .x0)).bytes at value
    rw [input_address entry, output_address entry] at value
    exact value
  · intro p stack slot
    have outside := returned.outside p
    rw [inverse_cpu, nested_frame_eq entry] at outside
    apply outside ?_ stack
    change ¬(⟨s.readReg64 .x1, 288⟩ : Region).Contains p
    rw [output_address entry]
    exact slot

set_option maxHeartbeats 5000000 in
theorem inverse_pair {base : Address} (c d : Invocation base) {s t : State} {offset}
    (left : Entered base c.cpu s inverseSite offset) (right : Entered base d.cpu t inverseSite offset)
    (ctxL : Context base c.cpu s) (ctxR : Context base d.cpu t)
    (canonL : (coefficients (layout c.cpu) s.mem .scratch 0).canonical)
    (canonR : (coefficients (layout d.cpu) t.mem .scratch 0).canonical)
    (sameLayout : layout c.cpu = layout d.cpu) (sameSP : s.sp = t.sp) :
    ∃ outL outR events, events.length ≤ BlsFp6Inverse.ARM64.instructionBound ∧
      ChildResult base c.cpu s outL inverseSite events ∧ ChildResult base d.cpu t outR inverseSite events := by
  have same : BlsFp6Inverse.ARM64.SamePublic s t := by
    refine ⟨sameSP, ?_, ?_, left.link.trans right.link.symm⟩
    · rw [input_address left, input_address right, sameLayout]
    · rw [output_address left, output_address right, sameLayout]
  obtain ⟨outL, outR, events, bound, walkL, walkR, resultL, resultR⟩ :=
    BlsFp6Inverse.ARM64.paired (inverse_invocation c left ctxL canonL)
      (inverse_invocation d right ctxR canonR) same
  exact ⟨outL, outR, events, bound, child_result c left ctxL canonL walkL resultL,
    child_result d right ctxR canonR walkR resultR⟩

end Crypto.BlsFp12Inverse.ARM64
