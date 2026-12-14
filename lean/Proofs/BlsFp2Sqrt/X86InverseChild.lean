import Proofs.BlsFp2Sqrt.X86Context

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp2Inverse.X86_64 (childAuthority)
open Crypto.BlsFpMul.X86_64 (Readable readLimbs)
open Crypto.BlsFpNeg (modulus)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint frame_base_end)
open Crypto.Poly1305.X86_64 (CodeAuthority)

set_option maxRecDepth 18000

abbrev InverseAt {base : Val} (c : Invocation base) (s t : Cpu) := Entered c 10 s t
abbrev InverseScope (base : Val) (s : Cpu) := BlsFpInverse.X86_64.Standard.scope build.adx (inverseAt base) s

def inverseImage : BlsFpInverse.X86_64.Standard.Image → Image
  | .inverse => .inverse
  | .power => .power
  | .multiply => .multiply

private theorem inverse_product (base : Val) : BlsFpInverse.X86_64.Standard.multiplyAt build.adx (inverseAt base) = multiplyAt base := by
  unfold BlsFpInverse.X86_64.Standard.multiplyAt
  rw [inverse_power, power_product]

private theorem image_address (base : Val) (r : BlsFpInverse.X86_64.Standard.Image) :
    BlsFpInverse.X86_64.Standard.imageBase build.adx (inverseAt base) r = codeBase base (inverseImage r) := by
  cases r
  · rfl
  · exact inverse_power base
  · exact inverse_product base

private theorem image_bytes (r : BlsFpInverse.X86_64.Standard.Image) :
    BlsFpInverse.X86_64.Standard.imageInstructions build.adx r = codeBytes (inverseImage r) := by cases r <;> rfl

private theorem image_area (base : Val) (r : BlsFpInverse.X86_64.Standard.Image) :
    BlsFpInverse.X86_64.Standard.codeArea build.adx (inverseAt base) r = codeArea base (inverseImage r) := by
  simp only [BlsFpInverse.X86_64.Standard.codeArea, image_address, image_bytes, codeArea]

def inverseFrame (s : Cpu) : Region := regionSlice (frame s) 8 1000

theorem inverse_shapes {base : Val} {c : Invocation base} {s t : Cpu} (entry : InverseAt c s t) :
    BlsFpInverse.X86_64.Standard.inputArea t = slot c.cpu 1 ∧ BlsFpInverse.X86_64.Standard.outputArea t = slot c.cpu 0 ∧
    BlsFpInverse.X86_64.Standard.frame t = inverseFrame c.cpu ∧ BlsFpInverse.X86_64.Standard.returnArea t = nestedReturn c.cpu := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold BlsFpInverse.X86_64.Standard.inputArea; rw [entry.arg0]; rfl
  · unfold BlsFpInverse.X86_64.Standard.outputArea; rw [entry.arg1 rfl]; rfl
  · unfold BlsFpInverse.X86_64.Standard.frame
    rw [entry.stack, work_address]
    change (⟨c.cpu.regs.get .rsp - 248#64 - 8#64 - 1000#64, 1000⟩ : Region) =
      ⟨c.cpu.regs.get .rsp - 1264#64 + 8#64, 1000⟩
    congr 1
    bv_omega
  · unfold BlsFpInverse.X86_64.Standard.returnArea
    rw [entry.stack]
    change (⟨(frame c.cpu).base + 1016#64 - 8#64, 8⟩ : Region) = ⟨(frame c.cpu).base + 1008#64, 8⟩
    congr 1
    bv_omega

theorem nested_return_value {base : Val} {c : Invocation base} {s t : Cpu} (entry : InverseAt c s t) :
    t.mem.readSize .q (t.regs.get .rsp) = resume 10 base := by
  rw [entry.memory, entry.stack]
  exact readSize_writeSize_q _ _ _

private theorem code_rights {base : Val} (c : Invocation base) (s : Cpu) (r : BlsFpInverse.X86_64.Standard.Image) :
    CodeAuthority (BlsFpInverse.X86_64.Standard.imageInstructions build.adx r) (BlsFpInverse.X86_64.Standard.imageBase build.adx (inverseAt base) r)
      (childAuthority c.authority (InverseScope base s)) := by
  rw [image_address, image_bytes]
  have old := c.codeRights (inverseImage r)
  refine ⟨?_, fun p h v => old.separate p h.1 v.1⟩
  intro i bound
  have original := old.code i bound
  have contains := caller_region_contains_offset _ (c.codeValid (inverseImage r)) i bound
  exact ⟨original.1, original.2, .inl (.inl ⟨r, (image_area base r).symm ▸ contains⟩)⟩

theorem narrow_read {authority : Authority} {scope : BorrowScope} {r : Region}
    (original : Readable r authority) (held : ∀ p, r.Contains p → scope.protected p) :
    Readable r (childAuthority authority scope) :=
  ⟨original.extent, fun p h => ⟨(original.read p h).1, (original.read p h).2, held p h⟩⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 5000000 in
def inverseInvocation {base : Val} {c : Invocation base} {s t : Cpu}
    (entry : InverseAt c s t) (ctx : Context c t)
    (valid : (readLimbs t.mem (slot c.cpu 1).base).value < modulus) :
    BlsFpInverse.X86_64.Standard.Invocation build.adx (inverseAt base) := by
  have src := (inverse_shapes entry).1
  have dst := (inverse_shapes entry).2.1
  have stack := (inverse_shapes entry).2.2.1
  have link := (inverse_shapes entry).2.2.2
  have eqOne : BlsFpInverse.X86_64.Standard.oneArea build.adx (inverseAt base) = oneArea base := by
    unfold BlsFpInverse.X86_64.Standard.oneArea oneArea; rw [inverse_power]
  have eqPool : BlsFpInverse.X86_64.Standard.poolArea build.adx (inverseAt base) = poolArea base := by
    unfold BlsFpInverse.X86_64.Standard.poolArea poolArea; rw [inverse_power]
  have rootRoom : ∀ p, (inverseFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) (by change 8 + 1000 ≤ 1264; decide)
  have edgeRoom : ∀ p, (nestedReturn c.cpu).Contains p → (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) (by change 1008 + 8 ≤ 1264; decide)
  have slotsApart : (slot c.cpu 0).Disjoint (slot c.cpu 1) :=
    regionSlices_disjoint _ 1016 48 1064 48 (frame_valid c) (by decide) (by change 1064+48 ≤ 1264; decide)
  have stackApart (i : Fin 4) : (inverseFrame c.cpu).Disjoint (slot c.cpu i) :=
    regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 8+1000 ≤ 1016 + 48 * Fin.val i; omega)
      (by have := i.isLt; change 1016 + 48 * Fin.val i + 48 ≤ 1264; omega)
  have sp : t.regs.get .rsp = c.cpu.regs.get .rsp - 256#64 := by
    rw [entry.stack, work_address, BitVec.sub_sub]; rfl
  have spToNat : (t.regs.get .rsp).toNat + 256 = (c.cpu.regs.get .rsp).toNat :=
    sp.symm ▸ frame_base_end _ _ (by have := c.stackAvailable; omega)
  refine {
    cpu := t
    authority := childAuthority c.authority (InverseScope base t)
    pc := entry.target
    active := entry.live
    loaded := ?_
    codeRights := code_rights c t
    codeValid := ?_
    canonicalPower := ?_
    canonicalMultiply := ?_
    canonicalAfterPow := (c.codeRights .inverse).code 35 (by cases build with | mk adx => letI : SqrtBuild := ⟨adx⟩; cases adx <;> decide +kernel) |>.1
    canonicalReturn := ?_
    stackAvailable := by have := c.stackAvailable; omega
    stackAligned := by have := c.stackAligned; omega
    input := ?_
    returnSlot := ?_
    literal := narrow_read c.inverseLiteral (fun p h => .inl (.inr (.inl h)))
    montgomeryOne := ?_
    constants := ?_
    stackRead := ?_
    stackWrite := ?_
    outputValid := dst.symm ▸ slot_valid c 0
    outputWrite := ?_
    disjoint := dst.symm ▸ src.symm ▸ slotsApart
    stackInput := stack.symm ▸ src.symm ▸ stackApart 1
    stackOutput := stack.symm ▸ dst.symm ▸ stackApart 0
    exclusiveShared := ?_
    inputAligned := src.symm ▸ slot_aligned c 1
    outputAligned := dst.symm ▸ slot_aligned c 0
    exponentAligned := c.alignedInverse
    poolAligned := eqPool.symm ▸ c.alignedPool
    inputReduced := ?_
    exponentMatch := ctx.inverse_exponent
    oneMatch := ?_
    poolMatch := ?_
    inverseMatch := ?_
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩ }
  · intro i; rw [image_bytes, image_address]; exact ctx.loaded _
  · intro i; rw [image_area]; exact c.codeValid _
  · rw [inverse_power]; exact c.childPC .power
  · rw [inverse_product]; exact c.childPC .multiply
  · rw [nested_return_value entry]; exact ((wrapper_rights c).code 458 (by first | decide +kernel | cases build with | mk adx => letI : SqrtBuild := ⟨adx⟩; cases adx <;> decide +kernel)).1
  · have r : Readable (BlsFpInverse.X86_64.Standard.inputArea t) c.authority :=
      ⟨src.symm ▸ slot_valid c 1, fun p h => c.stackRead p (slot_inside c 1 p (src ▸ h))⟩
    exact narrow_read r (fun p h => .inl (.inr (.inr (.inr (.inr (.inr ⟨h,
      fun w => slotsApart p ⟨dst ▸ w, src ▸ h⟩⟩))))))
  · have r : Readable (BlsFpInverse.X86_64.Standard.returnArea t) c.authority := by
      rw [link]
      exact ⟨regionSlice_valid _ _ _ (frame_valid c) (by change 1008+8 ≤ 1264; decide),
        fun p h => c.stackRead p (edgeRoom p h)⟩
    exact narrow_read r (fun _ h => .inl (.inr (.inr (.inr (.inr (.inl h))))))
  · exact narrow_read (eqOne.symm ▸ c.one) (fun p h => .inl (.inr (.inr (.inl h))))
  · exact narrow_read (eqPool.symm ▸ c.pool) (fun p h => .inl (.inr (.inr (.inr (.inl h)))))
  · intro p held
    have h := c.stackRead p (rootRoom p (stack ▸ held))
    exact ⟨h.1, h.2, .inr (.inl held)⟩
  · intro p held
    have h := c.stackWrite p (rootRoom p (stack ▸ held))
    exact ⟨h.1, h.2, .inl held⟩
  · intro p held
    have h := c.stackWrite p (slot_inside c 0 p (dst ▸ held))
    exact ⟨h.1, h.2, .inr held⟩
  · intro p owns shared
    have parentFrame : (frame c.cpu).Contains p := owns.elim
      (fun w => rootRoom p (stack ▸ w)) (fun w => slot_inside c 0 p (dst ▸ w))
    rcases shared with code | exp | one | pool | edge
    · obtain ⟨i, hit⟩ := code
      exact c.exclusiveShared p (.inl parentFrame) (.inl ⟨inverseImage i, image_area base i ▸ hit⟩)
    · exact c.exclusiveShared p (.inl parentFrame) (.inr (.inl (.inr (.inr (.inl exp)))))
    · exact c.exclusiveShared p (.inl parentFrame) (.inr (.inl (.inr (.inr (.inr (.inl (eqOne ▸ one)))))))
    · exact c.exclusiveShared p (.inl parentFrame) (.inr (.inl (.inr (.inr (.inr (.inr (.inl (eqPool ▸ pool))))))))
    · rcases owns with beginStack | beginOutput
      · have inner : (inverseFrame c.cpu).Contains p := stack ▸ beginStack
        have returnSlot : (nestedReturn c.cpu).Contains p := link ▸ edge
        exact regionSlices_disjoint _ 8 1000 1008 8 (frame_valid c) (by decide) (by change 1008 + 8 ≤ 1264; decide)
          p ⟨inner, returnSlot⟩
      · have res : (slot c.cpu 0).Contains p := dst ▸ beginOutput
        have returnSlot : (nestedReturn c.cpu).Contains p := link ▸ edge
        exact regionSlices_disjoint _ 1008 8 1016 48 (frame_valid c) (by decide) (by change 1016 + 48 ≤ 1264; decide)
          p ⟨returnSlot, res⟩
  · rw [BlsFpInverse.X86_64.Standard.inputValue, src]; exact valid
  · rw [eqOne]; exact ctx.one
  · unfold BlsFpInverse.X86_64.Standard.multiplyAt
    rw [inverse_power]
    cases build with | mk adx => letI : SqrtBuild := ⟨adx⟩; cases adx <;> exact ctx.pool
  · unfold BlsFpInverse.X86_64.Standard.multiplyAt
    rw [inverse_power]
    cases build with
    | mk adx =>
      letI : SqrtBuild := ⟨adx⟩
      cases adx
      · simp only [Bool.false_eq_true, if_false]
        rw [Crypto.BlsFpSqrt.X86_64.Standard.standard_inverse_address]
        exact ctx.inverse
      · simp only [if_true]
        rw [Crypto.BlsFpSqrt.X86_64.Standard.adx_inverse_address]
        exact ctx.inverse

end Crypto.BlsFp2Sqrt.X86_64
