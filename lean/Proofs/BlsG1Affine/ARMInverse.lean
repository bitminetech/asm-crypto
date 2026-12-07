import Proofs.BlsG1Affine.Canonical
import Proofs.BlsG1Affine.ARMContext
import Proofs.BlsFp2Inverse.ARMInverse

namespace Crypto.BlsG1Affine.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.HMACSHA256 (frame_base_end)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_mem view_pc view_live view_sp restore_linked_path)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

private abbrev Ready := Crypto.BlsFp2Inverse.ARM64.InverseReady

private def readyAnchor (base : Address) : Address :=
  inverseBase base - BitVec.ofInt 64 Crypto.BlsFp2Inverse.arm64InverseDelta

private theorem ready_target (base : Address) :
    Crypto.BlsFp2Inverse.ARM64.inverseAt (readyAnchor base) = inverseBase base := by
  exact BitVec.sub_add_cancel _ _

private noncomputable def inverseView (base : Address) (s : State) : State :=
  view (Crypto.BlsFpInverse.ARM64.scope (inverseBase base) s) s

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
    (out : Crypto.BlsFpInverse.ARM64.outputArea s =
      (Operand.temporary 0).area (layout c.cpu))
    (nested : Crypto.BlsFpInverse.ARM64.frame s = (layout c.cpu).child) {p : Address}
    (h : (Crypto.BlsFpInverse.ARM64.scope (inverseBase base) s).exclusive p) :
    (scope base c.cpu).exclusive p := by
  rcases h with result | stack
  · rw [out] at result
    exact .inr (work_inside c p (Operand.inside (valid_layout c) result))
  · exact .inr (child_inside c p (nested ▸ stack))

theorem constant_fields {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) :
    let p := inverseBase base
    let exponent := Crypto.BlsFpInverse.ARM64.exponentArea p
    let one := Crypto.BlsFpInverse.ARM64.oneArea p
    let pool := Crypto.BlsFpInverse.ARM64.modulusArea p
    Crypto.BlsFpNeg.ARM64.readWords s.mem exponent.base =
      Crypto.BlsFpNeg.ARM64.readWords c.cpu.mem exponent.base ∧
    Crypto.BlsFpNeg.ARM64.readWords s.mem one.base =
      Crypto.BlsFpNeg.ARM64.readWords c.cpu.mem one.base ∧
    Crypto.BlsFpNeg.ARM64.readWords s.mem pool.base =
      Crypto.BlsFpNeg.ARM64.readWords c.cpu.mem pool.base ∧
    s.mem.read64 (pool.base + 48#64) = c.cpu.mem.read64 (pool.base + 48#64) := by
  dsimp only
  let pool := Crypto.BlsFpInverse.ARM64.modulusArea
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
    Crypto.BlsFpInverse.ARM64.frame s = (layout c.cpu).child := by
  rw [nested_frame]
  change (⟨s.sp - 1040#64, 1040⟩ : Region) = _
  rw [entry.pointers.work]

private theorem inverse_input {base : Address} {o s : State} {off}
    (entry : Entered base o s inverseSite off) :
    Crypto.BlsFpInverse.ARM64.inputArea s = (Operand.input 2).area (layout o) := by
  unfold Crypto.BlsFpInverse.ARM64.inputArea
  rw [entry.argument0 (.input 2) rfl]
  rfl

private theorem inverse_output {base : Address} {o s : State} {off}
    (entry : Entered base o s inverseSite off) :
    Crypto.BlsFpInverse.ARM64.outputArea s = (Operand.temporary 0).area (layout o) := by
  unfold Crypto.BlsFpInverse.ARM64.outputArea
  rw [entry.argument1 (.temporary 0) rfl]
  rfl

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2500000 in
private theorem inverse_ready {base : Address} (c : Invocation base) {s : State} {off}
    (entry : Entered base c.cpu s inverseSite off) (ctx : Context base c.cpu s)
    (canonical : reduced (read (layout c.cpu) s.mem (.input 2))) : Ready (readyAnchor base) s := by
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
  refine {
    live := entry.live
    pc := entry.pc.trans (ready_target base).symm
    alignedPC := by rw [ready_target]; exact inverse_pc_aligned c
    alignedSP := work_aligned c entry.pointers
    alignedReturn := entry.linkAligned
    alignedInput := by rw [reads]; exact address_aligned c (.input 2)
    alignedOutput := by rw [writes]; exact address_aligned c (.temporary 0)
    alignedExponent := by rw [ready_target]; exact c.exponentAligned
    stackAvailable := fit
    validInput := reads.symm ▸ Operand.valid valid (.input 2)
    validOutput := writes.symm ▸ Operand.valid valid (.temporary 0)
    validStack := by
      rw [stack]
      exact Crypto.HMACSHA256.regionSlice_valid _ _ _ (frame_valid c) (by change 0 + 1040 ≤ 1280; decide)
    validCode := fun i => by rw [ready_target]; exact c.validCode (.inverse i)
    validExponent := by rw [ready_target]; exact c.exponentValid
    validOne := by rw [ready_target]; exact c.oneValid
    validModulus := by rw [ready_target]; exact c.modulusValid
    apart := by rw [reads, writes]; exact Operand.disjoint valid (by decide)
    stackInput := by
      rw [reads, stack]
      exact fun p ⟨child, operand⟩ => Operand.outsideChild valid operand child
    stackOutput := by
      rw [writes, stack]
      exact fun p ⟨child, operand⟩ => Operand.outsideChild valid operand child
    noCodeWrite := ?_
    noConstantWrite := ?_
    loaded := fun i => by rw [ready_target]; exact ctx.loaded (.inverse i)
    readInput := fun p h => ctx.readOperand c (.input 2) (by decide) p (reads ▸ h)
    writeOutput := fun p h => ctx.writeOperand c (.temporary 0) (by decide) p (writes ▸ h)
    readStack := fun p h => ctx.read p (c.readStack p (child_inside c p (stack ▸ h)))
    writeStack := fun p h => ctx.write p (c.writeStack p (child_inside c p (stack ▸ h)))
    readConstants := ?_
    canonical := by unfold Crypto.BlsFpInverse.ARM64.inputValue; rw [reads]; exact canonical
    exponentValue := by rw [ready_target]; exact (congrArg Words.value constants.1).trans c.exponentValue
    oneValue := by rw [ready_target]; exact (congrArg Words.value constants.2.1).trans c.oneValue
    modulusValue := by rw [ready_target]; exact constants.2.2.1.trans c.modulusValue
    inverseValue := by rw [ready_target]; exact constants.2.2.2.trans c.inverseValue }
  · rw [ready_target]
    intro p h ⟨i, hit⟩
    exact c.noCodeWrite p (narrowed c writes stack h) ⟨.inverse i, hit⟩
  · rw [ready_target]
    intro p h hit
    exact c.noConstantWrite p (narrowed c writes stack h) hit
  · rw [ready_target]
    intro p h
    exact ctx.read p (c.readConstants p h)

private theorem invocation_view {base : Address} {s : State} (ready : Ready (readyAnchor base) s) :
    (Crypto.BlsFp2Inverse.ARM64.inverseInvocation ready).cpu = inverseView base s := by
  change view (Crypto.BlsFpInverse.ARM64.scope
    (Crypto.BlsFp2Inverse.ARM64.inverseAt (readyAnchor base)) s) s = _
  rw [ready_target]
  rfl

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3500000 in
private theorem inverse_result {base : Address} (c : Invocation base) {s child : State}
    {off events} (entry : Entered base c.cpu s inverseSite off) (ready : Ready (readyAnchor base) s)
    (walk : LinkedExecution (Crypto.BlsFpInverse.ARM64.imageAt
      (Crypto.BlsFp2Inverse.ARM64.inverseAt (readyAnchor base)))
      (Crypto.BlsFp2Inverse.ARM64.inverseInvocation ready).cpu events child)
    (result : Crypto.BlsFpInverse.ARM64.SerialResult (Crypto.BlsFp2Inverse.ARM64.inverseInvocation ready) child) :
    ∃ out, ChildResult base c.cpu s out inverseSite events := by
  obtain ⟨out, path, projected, outside⟩ := restore_linked_path walk s (invocation_view ready)
  rw [ready_target] at path
  have old := invocation_view ready
  have outsideChild (p : Address) (stack : ¬(layout c.cpu).child.Contains p)
      (written : ¬(inverseSite.output.area (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply outside p
    rintro (output | nested)
    · exact written (inverse_output entry ▸ output)
    · exact stack (inverse_frame c entry ▸ nested)
  have keep := Crypto.BlsFp6Mul.ARM64.ModeledCPUABI.register_frame
    (Crypto.BlsFpInverse.ARM64.serial_abi _ walk result)
  rw [old] at keep
  have effect : child = view (Crypto.BlsFpInverse.ARM64.scope (inverseBase base) s) out := projected
  rw [effect] at keep
  refine ⟨out, embed_inverse path, ⟨?_, fun op unequal => read_kept (valid_layout c) unequal.symm outsideChild⟩,
    outsideChild, ?_, ?_, ?_, ?_⟩
  · have value := result.value
    rw [old, effect] at value
    unfold Crypto.BlsFpInverse.ARM64.inverseValue Crypto.BlsFpInverse.ARM64.inputValue at value
    have src : Crypto.BlsFpInverse.ARM64.inputArea (inverseView base s) =
        Crypto.BlsFpInverse.ARM64.inputArea s := by
      unfold inverseView Crypto.BlsFpInverse.ARM64.inputArea
      rw [view_reg]
    have dst : Crypto.BlsFpInverse.ARM64.outputArea (inverseView base s) =
        Crypto.BlsFpInverse.ARM64.outputArea s := by
      unfold inverseView Crypto.BlsFpInverse.ARM64.outputArea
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
    ∃ outL outR events, events.length ≤ Crypto.BlsFpInverse.ARM64.instructionBound ∧
      ChildResult base c.cpu s outL inverseSite events ∧ ChildResult base d.cpu t outR inverseSite events := by
  let readyL := inverse_ready c left ctxL canonL
  let readyR := inverse_ready d right ctxR canonR
  have same : Crypto.BlsFpInverse.ARM64.SamePublic
      (Crypto.BlsFp2Inverse.ARM64.inverseInvocation readyL)
      (Crypto.BlsFp2Inverse.ARM64.inverseInvocation readyR) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [invocation_view, inverseView, view_sp, left.pointers.work, right.pointers.work, sameLayout]
    · simp only [invocation_view, inverseView, Crypto.BlsFpInverse.ARM64.inputArea, view_reg,
        left.argument0 (.input 2) rfl, right.argument0 (.input 2) rfl, sameLayout]
    · simp only [invocation_view, inverseView, Crypto.BlsFpInverse.ARM64.outputArea, view_reg,
        left.argument1 (.temporary 0) rfl, right.argument1 (.temporary 0) rfl, sameLayout]
    · simpa only [invocation_view, inverseView, view_reg] using left.link.trans right.link.symm
  obtain ⟨_, _, events, bound, walkL, walkR, resultL, resultR⟩ :=
    Crypto.BlsFpInverse.ARM64.paired same
  obtain ⟨outL, factL⟩ := inverse_result c left readyL walkL resultL
  obtain ⟨outR, factR⟩ := inverse_result d right readyR walkR resultR
  exact ⟨outL, outR, events, bound, factL, factR⟩

end Crypto.BlsG1Affine.ARM64
