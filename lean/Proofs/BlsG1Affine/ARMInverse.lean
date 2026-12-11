import Proofs.BlsG1Affine.Canonical
import Proofs.BlsG1Affine.ARMContext
import Proofs.BlsFpInverse.ARMStandardAmbient

namespace Crypto.BlsG1Affine.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.HMACSHA256 (frame_base_end)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_mem view_pc view_live view_sp code_view view_scoped restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

private noncomputable def inverseView (base : Address) (s : State) : State :=
  view (Crypto.BlsFpInverse.ARM64.Standard.scope (inverseBase base) s) s

private theorem words_view (borrow : BorrowScope) (s : State) (p : Address) :
    readWords (view borrow s).mem p = readWords s.mem p := by
  simp only [view_mem, readWords, restricted_read64]

def inverseSite : Site := ⟨.temporary 0, .inverse (.input 2)⟩

private theorem inverse_pc_aligned {base : Address} (c : Invocation base) :
    (inverseBase base).toNat % 4 = 0 := by
  unfold inverseBase childBase
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, c.alignedPC]
  decide

private theorem narrowed {base : Address} (c : Invocation base) {s : State}
    (out : Crypto.BlsFpInverse.ARM64.Standard.outputArea s =
      (Operand.temporary 0).area (layout c.cpu))
    (nested : Crypto.BlsFpInverse.ARM64.Standard.frame s = (layout c.cpu).child) {p : Address}
    (h : (Crypto.BlsFpInverse.ARM64.Standard.scope (inverseBase base) s).exclusive p) :
    (scope base c.cpu).exclusive p := by
  rcases h with result | stack
  · rw [out] at result
    exact .inr (work_inside c p (Operand.inside (valid_layout c) result))
  · exact .inr (child_inside c p (nested ▸ stack))

theorem constant_fields {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) :
    let p := inverseBase base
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
    (inverseBase base)
  refine ⟨read_field_agree _ c.exponentValid (fun p h => ctx.constants p (.inl h)),
    read_field_agree _ c.oneValid (fun p h => ctx.constants p (.inr (.inl h))), ?_, ?_⟩
  · have valid : (⟨pool.base, 48⟩ : Region).Valid := by
      have h := c.modulusValid
      change pool.base.toNat + 56 ≤ 2^64 at h
      change pool.base.toNat + 48 ≤ 2^64
      omega
    apply read_field_agree _ valid
    intro p h
    apply ctx.constants p ∘ Or.inr ∘ Or.inr
    change pool.base.toNat ≤ p.toNat ∧ p.toNat < pool.base.toNat + 56
    change pool.base.toNat ≤ p.toNat ∧ p.toNat < pool.base.toNat + 48 at h
    exact ⟨h.1, by have := h.2; omega⟩
  · apply read64_eq_of_cells _
    intro i
    apply ctx.constants _ ∘ Or.inr ∘ Or.inr
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.modulusValid _ (by
      have := i.isLt
      change 48 + i.val < 56
      omega)

private theorem inverse_frame {base : Address} (c : Invocation base) {s : State} {off}
    (entry : Entered base c.cpu s inverseSite off) :
    Crypto.BlsFpInverse.ARM64.Standard.frame s = (layout c.cpu).child := by
  rw [nested_frame]
  change (⟨s.sp - 1040#64, 1040⟩ : Region) = _
  rw [entry.pointers.work]

private theorem inverse_input {base : Address} {o s : State} {off}
    (entry : Entered base o s inverseSite off) :
    Crypto.BlsFpInverse.ARM64.Standard.inputArea s = (Operand.input 2).area (layout o) := by
  unfold Crypto.BlsFpInverse.ARM64.Standard.inputArea
  rw [entry.argument0 (.input 2) rfl]
  rfl

private theorem inverse_output {base : Address} {o s : State} {off}
    (entry : Entered base o s inverseSite off) :
    Crypto.BlsFpInverse.ARM64.Standard.outputArea s = (Operand.temporary 0).area (layout o) := by
  unfold Crypto.BlsFpInverse.ARM64.Standard.outputArea
  rw [entry.argument1 (.temporary 0) rfl]
  rfl

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
private noncomputable def inverseInvocation {base : Address} (c : Invocation base) {s : State} {off}
    (entry : Entered base c.cpu s inverseSite off) (ctx : Context base c.cpu s)
    (canonical : reduced (read (layout c.cpu) s.mem (.input 2))) : Crypto.BlsFpInverse.ARM64.Standard.Invocation (inverseBase base) := by
  have reads := inverse_input entry
  have writes := inverse_output entry
  have stack := inverse_frame c entry
  have valid := valid_layout c
  have fit : 1040 ≤ s.sp.toNat := by
    rw [entry.pointers.work]
    have enough : 1280 ≤ c.cpu.sp.toNat := c.stackAvailable
    have endFrame := frame_base_end c.cpu.sp 240 (by omega)
    change 1040 ≤ (c.cpu.sp - 240#64).toNat
    omega
  have constants := constant_fields c ctx
  let sc := Crypto.BlsFpInverse.ARM64.Standard.scope (inverseBase base) s
  have readInputOwned (p : Address) (h : (Crypto.BlsFpInverse.ARM64.Standard.inputArea s).Contains p) :
      sc.protected p := .inl (.inr (.inr h))
  have resultOwned (p : Address) (h : (Crypto.BlsFpInverse.ARM64.Standard.outputArea s).Contains p) :
      sc.exclusive p := .inl h
  have frameOwned (p : Address) (h : (Crypto.BlsFpInverse.ARM64.Standard.frame s).Contains p) :
      sc.exclusive p := .inr h
  refine {
    cpu := inverseView base s
    permissions := ?_
    active := entry.live
    pc := entry.pc
    alignedPC := inverse_pc_aligned c
    alignedSP := work_aligned c (s := s) entry.pointers
    returnAligned := entry.linkAligned
    inputAligned := by change (Crypto.BlsFpInverse.ARM64.Standard.inputArea s).base.toNat % 8 = 0; rw [reads]; exact address_aligned c (.input 2)
    outputAligned := by change (Crypto.BlsFpInverse.ARM64.Standard.outputArea s).base.toNat % 8 = 0; rw [writes]; exact address_aligned c (.temporary 0)
    exponentAligned := c.exponentAligned
    stackAvailable := fit
    inputValid := reads.symm ▸ Operand.valid valid (.input 2)
    outputValid := writes.symm ▸ Operand.valid valid (.temporary 0)
    stackValid := by
      change (Crypto.BlsFpInverse.ARM64.Standard.frame s).Valid
      rw [stack]
      exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (frame_valid c) (by change 0 + 1040 ≤ 1280; decide)
    codeValid := fun i => c.validCode (.inverse i)
    exponentValid := c.exponentValid
    oneValid := c.oneValid
    modulusValid := c.modulusValid
    disjoint := by
      change (Crypto.BlsFpInverse.ARM64.Standard.outputArea s).Disjoint (Crypto.BlsFpInverse.ARM64.Standard.inputArea s)
      rw [reads, writes]; exact Operand.disjoint valid (by decide)
    stackInput := by
      change (Crypto.BlsFpInverse.ARM64.Standard.frame s).Disjoint (Crypto.BlsFpInverse.ARM64.Standard.inputArea s)
      rw [reads, stack]
      exact fun p ⟨child, operand⟩ => Operand.outsideChild valid operand child
    stackOutput := by
      change (Crypto.BlsFpInverse.ARM64.Standard.frame s).Disjoint (Crypto.BlsFpInverse.ARM64.Standard.outputArea s)
      rw [writes, stack]
      exact fun p ⟨child, operand⟩ => Operand.outsideChild valid operand child
    codeDisjoint := ?_
    constantsDisjoint := ?_
    loaded := ?_
    readInput := fun p h => restrict_byte_read (readInputOwned p h) (ctx.readOperand c (.input 2) (by decide) p (reads ▸ h))
    writeOutput := fun p h => restrict_byte_write (resultOwned p h) (ctx.writeOperand c (.temporary 0) (by decide) p (writes ▸ h))
    readStack := fun p h => restrict_byte_read (.inr (frameOwned p h)) (ctx.read p (c.readStack p (child_inside c p (stack ▸ h))))
    writeStack := fun p h => restrict_byte_write (frameOwned p h) (ctx.write p (c.writeStack p (child_inside c p (stack ▸ h))))
    readConstants := ?_
    inputReduced := by
      change (readWords (inverseView base s).mem (Crypto.BlsFpInverse.ARM64.Standard.inputArea s).base).value < modulus
      rw [reads]
      simpa only [inverseView, words_view] using canonical
    exponentValue := by simpa only [inverseView, words_view] using (congrArg Words.value constants.1).trans c.exponentValue
    oneValue := by simpa only [inverseView, words_view] using (congrArg Words.value constants.2.1).trans c.oneValue
    modulusValue := by simpa only [inverseView, words_view] using constants.2.2.1.trans c.modulusValue
    inverseValue := by simpa only [inverseView, view_mem, restricted_read64] using constants.2.2.2.trans c.inverseValue }
  · change ∀ p, sc.exclusive p → ¬Crypto.BlsFpInverse.ARM64.Standard.codeMember (inverseBase base) p
    intro p h member
    obtain ⟨i, hit⟩ := member
    exact c.noCodeWrite p (narrowed c writes stack h) ⟨.inverse i, hit⟩
  · change ∀ p, sc.exclusive p → ¬constantMember base p
    intro p h hit
    exact c.noConstantWrite p (narrowed c writes stack h) hit
  · intro i
    apply code_view (ctx.loaded (.inverse i))
    intro j hj
    refine .inl (.inl ⟨i, ?_⟩)
    have eq : (Crypto.BlsFpInverse.ARM64.Standard.imageAt (inverseBase base) i).base =
        (Crypto.BlsFpInverse.ARM64.Standard.codeArea (inverseBase base) i).base := by cases i <;> rfl
    change (Crypto.BlsFpInverse.ARM64.Standard.codeArea (inverseBase base) i).Contains
      ((Crypto.BlsFpInverse.ARM64.Standard.imageAt (inverseBase base) i).base + BitVec.ofNat 64 j)
    rw [eq]
    refine caller_region_contains_offset _ (c.validCode (.inverse i)) j ?_
    have bound : (imageAt base (.inverse i)).code.length ≤ (codeArea base (.inverse i)).bytes := by
      cases i
      · simp only [imageAt, codeArea, Crypto.BlsFpInverse.ARM64.Standard.imageAt,
          Crypto.BlsFpInverse.ARM64.Standard.codeArea, Crypto.Poly1305.ARM64.routineImage,
          Crypto.HMACSHA256.ARM64.programAt]
        exact Nat.le_of_eq Crypto.BlsFpInverse.ARM64.Standard.wrapper_size
      · simp only [imageAt, codeArea, Crypto.BlsFpInverse.ARM64.Standard.imageAt,
          Crypto.BlsFpInverse.ARM64.Standard.codeArea, Crypto.BlsFpPow.ARM64.Standard.wrapperArea,
          Crypto.BlsFpPow.ARM64.Standard.wrapperImage, Crypto.Poly1305.ARM64.routineImage,
          Crypto.HMACSHA256.ARM64.programAt]
        exact Nat.le_of_eq Crypto.BlsFpInverse.ARM64.Standard.power_size
      · simp only [imageAt, codeArea, Crypto.BlsFpInverse.ARM64.Standard.imageAt,
          Crypto.BlsFpInverse.ARM64.Standard.codeArea, Crypto.BlsFpMul.ARM64.StandardCall.imageRegion,
          Crypto.BlsFpMul.ARM64.StandardPublic.program, Crypto.Poly1305.ARM64.routineImage,
          Crypto.HMACSHA256.ARM64.programAt]
        exact Nat.le_of_eq Crypto.BlsFpInverse.ARM64.Standard.product_size
    exact Nat.lt_of_lt_of_le hj bound
  · exact view_scoped sc s.mem
  · intro p h
    exact restrict_byte_read (.inl (.inr (.inl h))) (ctx.read p (c.readConstants p h))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3500000 in
private theorem inverse_result {base : Address} (c : Invocation base) {s child : State}
    {off events} (entry : Entered base c.cpu s inverseSite off) (ctx : Context base c.cpu s) (canonical : reduced (read (layout c.cpu) s.mem (.input 2)))
    (walk : LinkedExecution (Crypto.BlsFpInverse.ARM64.Standard.imageAt
      (inverseBase base))
      (inverseInvocation c entry ctx canonical).cpu events child)
    (result : Crypto.BlsFpInverse.ARM64.Standard.SerialResult (inverseInvocation c entry ctx canonical) child) :
    ∃ out, ChildResult base c.cpu s out inverseSite events := by
  obtain ⟨out, path, projected, outside⟩ := restore_linked_path walk s (show (inverseInvocation c entry ctx canonical).cpu = inverseView base s from rfl)
  have old : (inverseInvocation c entry ctx canonical).cpu = inverseView base s := rfl
  have outsideChild (p : Address) (stack : ¬(layout c.cpu).child.Contains p)
      (written : ¬(inverseSite.output.area (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply outside p
    rintro (output | nested)
    · exact written (inverse_output entry ▸ output)
    · exact stack (inverse_frame c entry ▸ nested)
  have keep := Crypto.BlsFp6Mul.ARM64.ModeledCPUABI.register_frame
    (Crypto.BlsFpInverse.ARM64.Standard.serial_abi _ walk result)
  rw [old] at keep
  have effect : child = view (Crypto.BlsFpInverse.ARM64.Standard.scope (inverseBase base) s) out := projected
  rw [effect] at keep
  refine ⟨out, embed_inverse path, ⟨?_, fun op unequal => read_kept (valid_layout c) unequal.symm outsideChild⟩,
    outsideChild, ?_, ?_, ?_, ?_⟩
  · have value := result.value
    rw [old, effect] at value
    unfold Crypto.BlsFpInverse.ARM64.Standard.inverseValue Crypto.BlsFpInverse.ARM64.Standard.inputValue at value
    have src : Crypto.BlsFpInverse.ARM64.Standard.inputArea (inverseView base s) =
        Crypto.BlsFpInverse.ARM64.Standard.inputArea s := by
      unfold inverseView Crypto.BlsFpInverse.ARM64.Standard.inputArea
      rw [view_reg]
    have dst : Crypto.BlsFpInverse.ARM64.Standard.outputArea (inverseView base s) =
        Crypto.BlsFpInverse.ARM64.Standard.outputArea s := by
      unfold inverseView Crypto.BlsFpInverse.ARM64.Standard.outputArea
      rw [view_reg]
    -- The destination address belongs to the original entry state.
    rw [dst, src] at value
    simp only [inverseView, words_view] at value
    rw [inverse_input entry, inverse_output entry] at value
    exact value
  · simpa only [old, effect, inverseView, view_pc, view_reg] using result.pc
  · simpa only [effect, inverseView, view_live] using result.live
  · simpa only [old, effect, inverseView, view_sp] using result.stack
  · refine ⟨?_, keep.vectors, keep.fpsr, keep.threadPointer⟩
    intro r h
    simpa only [inverseView, view_reg] using keep.regs r h

set_option maxRecDepth 15000 in
theorem inverse_pair {base : Address} (c d : Invocation base) {s t : State} {off}
    (left : Entered base c.cpu s inverseSite off) (right : Entered base d.cpu t inverseSite off)
    (ctxL : Context base c.cpu s) (ctxR : Context base d.cpu t)
    (canonL : reduced (read (layout c.cpu) s.mem (.input 2)))
    (canonR : reduced (read (layout d.cpu) t.mem (.input 2)))
    (sameLayout : layout c.cpu = layout d.cpu) :
    ∃ outL outR events, events.length ≤ Crypto.BlsFpInverse.ARM64.Standard.instructionBound ∧
      ChildResult base c.cpu s outL inverseSite events ∧ ChildResult base d.cpu t outR inverseSite events := by
  let readyL := inverseInvocation c left ctxL canonL
  let readyR := inverseInvocation d right ctxR canonR
  have same : Crypto.BlsFpInverse.ARM64.Standard.SamePublic
      readyL readyR := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [readyL, readyR, inverseInvocation, inverseView, view_sp, left.pointers.work, right.pointers.work, sameLayout]
    · simp only [readyL, readyR, inverseInvocation, inverseView, Crypto.BlsFpInverse.ARM64.Standard.inputArea, view_reg,
        left.argument0 (.input 2) rfl, right.argument0 (.input 2) rfl, sameLayout]
    · simp only [readyL, readyR, inverseInvocation, inverseView, Crypto.BlsFpInverse.ARM64.Standard.outputArea, view_reg,
        left.argument1 (.temporary 0) rfl, right.argument1 (.temporary 0) rfl, sameLayout]
    · simpa only [readyL, readyR, inverseInvocation, inverseView, view_reg] using left.link.trans right.link.symm
  obtain ⟨_, _, events, bound, walkL, walkR, resultL, resultR⟩ :=
    Crypto.BlsFpInverse.ARM64.Standard.paired same
  obtain ⟨outL, factL⟩ := inverse_result c left ctxL canonL walkL resultL
  obtain ⟨outR, factR⟩ := inverse_result d right ctxR canonR walkR resultR
  exact ⟨outL, outR, events, bound, factL, factR⟩

end Crypto.BlsG1Affine.ARM64
