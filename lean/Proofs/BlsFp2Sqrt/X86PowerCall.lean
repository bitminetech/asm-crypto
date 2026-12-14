import Proofs.BlsFp2Sqrt.X86InverseChild
import Proofs.BlsFp2Sqrt.X86PowerResult

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.BlsFp2Inverse.X86_64 (childAuthority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)
open Crypto.BlsFpMul.X86_64 (Readable readLimbs)
open Crypto.BlsFpNeg (modulus)

abbrev PowerScope (base : Val) (s : Cpu) := BlsFpPow.X86_64.Standard.scope build.adx (powerAt base) s

structure PowerAt {base : Val} (c : Invocation base) (s : Cpu) (d : Fin 4) : Prop where
  pc : s.rip = powerAt base
  active : s.ms = none
  stack : s.regs.get .rsp = (workArea c.cpu).base - 8#64
  source : BlsFpPow.X86_64.Standard.baseArea s = slot c.cpu 1
  exponent : BlsFpPow.X86_64.Standard.exponentArea s = exponentArea base
  destination : BlsFpPow.X86_64.Standard.outputArea s = slot c.cpu d
  returnValid : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  reduced : (readLimbs s.mem (slot c.cpu 1).base).value < modulus
  apart : d ≠ 1

theorem power_entered {base : Val} {c : Invocation base} {s t : Cpu} {i : Site} {d : Fin 4}
    (entry : Entered c i s t) (kind : (site i).routine = .power)
    (src : (site i).firstArg = .work 1) (dst : (site i).thirdArg = some (.work d))
    (expo : (site i).secondArg = .sqrtExponent) (canonicalInput : (readLimbs t.mem (slot c.cpu 1).base).value < modulus)
    (resumeValid : canonical (resume i base) = true) (apart : d ≠ 1) : PowerAt c t d := by
  refine ⟨?_, entry.live, entry.stack, ?_, ?_, ?_, ?_, canonicalInput, apart⟩
  · rw [entry.target, kind]; rfl
  · unfold BlsFpPow.X86_64.Standard.baseArea; rw [entry.arg0, src]; rfl
  · unfold BlsFpPow.X86_64.Standard.exponentArea; rw [entry.arg1 (by fin_cases i <;> first | rfl | cases expo), expo]; rfl
  · unfold BlsFpPow.X86_64.Standard.outputArea; rw [entry.arg2 _ dst]; rfl
  · rw [entry.memory, entry.stack, readSize_writeSize_q]
    exact resumeValid

def powerFrame (s : Cpu) : Region := regionSlice (frame s) 72 936

theorem power_frame {base : Val} {c : Invocation base} {s : Cpu} {d : Fin 4} (p : PowerAt c s d) :
    BlsFpPow.X86_64.Standard.frame s = powerFrame c.cpu := by
  unfold BlsFpPow.X86_64.Standard.frame
  rw [p.stack, work_address]
  change (⟨c.cpu.regs.get .rsp - 248#64 - 8#64 - 936#64, 936⟩ : Region) =
    ⟨c.cpu.regs.get .rsp - 1264#64 + 72#64, 936⟩
  congr 1
  bv_omega

set_option maxRecDepth 18000 in
private theorem power_return {base : Val} {c : Invocation base} {s : Cpu} {d : Fin 4} (p : PowerAt c s d) :
    BlsFpPow.X86_64.Standard.returnArea s = nestedReturn c.cpu := by
  unfold BlsFpPow.X86_64.Standard.returnArea
  rw [p.stack]
  change (⟨(frame c.cpu).base + 1016#64 - 8#64, 8⟩ : Region) =
    ⟨(frame c.cpu).base + 1008#64, 8⟩
  have same (x : Val) : x + 1016#64 - 8#64 = x + 1008#64 := by bv_omega
  exact congrArg (fun a => (⟨a, 8⟩ : Region)) (same _)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
def powerInvocation {base : Val} {c : Invocation base} {s : Cpu} {d : Fin 4}
    (p : PowerAt c s d) (ctx : Context c s) : BlsFpPow.X86_64.Standard.Invocation build.adx (powerAt base) := by
  have child := power_frame p
  have link := power_return p
  have src := p.source
  have out := p.destination
  have expo := p.exponent
  have product := power_product base
  have eqPool : BlsFpPow.X86_64.Standard.poolArea build.adx (powerAt base) = poolArea base := by
    rfl
  have rootRoom : ∀ p, (powerFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) (by change 72+936 ≤ 1264; decide)
  have edgeRoom : ∀ p, (nestedReturn c.cpu).Contains p → (frame c.cpu).Contains p :=
    regionSlice_inside _ _ _ (frame_valid c) (by change 1008+8 ≤ 1264; decide)
  have stackSlot (i : Fin 4) : (powerFrame c.cpu).Disjoint (slot c.cpu i) :=
    regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 72+936 ≤ 1016 + 48 * Fin.val i; omega)
      (by have := i.isLt; change 1016 + 48 * Fin.val i + 48 ≤ 1264; omega)
  have linkSlot (i : Fin 4) : (nestedReturn c.cpu).Disjoint (slot c.cpu i) :=
    regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by change 1008+8 ≤ 1016 + 48 * Fin.val i; omega)
      (by have := i.isLt; change 1016 + 48 * Fin.val i + 48 ≤ 1264; omega)
  have pairApart : (slot c.cpu d).Disjoint (slot c.cpu 1) := by
    have h : Fin.val d ≠ Fin.val (1 : Fin 4) := fun h => p.apart (Fin.eq_of_val_eq h)
    by_cases ordered : Fin.val d < 1
    · exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by change 1016 + 48 * Fin.val d + 48 ≤ 1064; omega) (by change 1064+48 ≤ 1264; decide)
    · intro q ⟨live, dead⟩
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by change 1064+48 ≤ 1016 + 48 * Fin.val d; omega)
        (by have := d.isLt; change 1016 + 48 * Fin.val d + 48 ≤ 1264; omega) q ⟨dead, live⟩
  have realSP : s.regs.get .rsp = c.cpu.regs.get .rsp - 256#64 := by
    rw [p.stack, work_address, BitVec.sub_sub]; rfl
  have spNat : (s.regs.get .rsp).toNat + 256 = (c.cpu.regs.get .rsp).toNat :=
    realSP.symm ▸ frame_base_end _ _ (by have := c.stackAvailable; omega)
  have holds (a : Val) (owned : (PowerScope base s).exclusive a) : (scope base c.cpu).exclusive a :=
    .inl (owned.elim (fun h => rootRoom a (child ▸ h)) (fun h => slot_inside c d a (out ▸ h)))
  have exponentRO (a : Val) (write : (PowerScope base s).exclusive a)
      (h : (BlsFpPow.X86_64.Standard.exponentArea s).Contains a) : False :=
    c.exclusiveShared a (holds a write) (.inr (.inl (.inl (expo ▸ h))))
  have oneRO (a : Val) (write : (PowerScope base s).exclusive a) (h : (oneArea base).Contains a) : False :=
    c.exclusiveShared a (holds a write) (.inr (.inl (.inr (.inr (.inr (.inl h))))))
  have poolRO (a : Val) (write : (PowerScope base s).exclusive a)
      (h : (BlsFpPow.X86_64.Standard.poolArea build.adx (powerAt base)).Contains a) : False :=
    c.exclusiveShared a (holds a write) (.inr (.inl (.inr (.inr (.inr (.inr (.inl (eqPool ▸ h))))))))
  refine {
    cpu := s
    authority := childAuthority c.authority (PowerScope base s)
    pc := p.pc
    active := p.active
    image := ctx.loaded .power
    multiply := ?_
    wrapperExtent := c.codeValid .power
    productExtent := ?_
    wrapperRights := ?_
    productRights := ?_
    calleeTarget := product.symm ▸ c.childPC .multiply
    returnTarget := p.returnValid
    stackAvailable := by have := c.stackAvailable; omega
    stackAligned := by have := c.stackAligned; omega
    stackRead := ?_
    stackWrite := ?_
    input := ?_
    exponent := narrow_read (expo.symm ▸ c.exponent) (fun _ h => .inl (.inr (.inr (.inr (.inr (.inl h))))))
    savedReturn := ?_
    one := narrow_read c.one (fun _ h => .inl (.inr (.inr (.inr (.inl h)))))
    constants := narrow_read (eqPool.symm ▸ c.pool) (fun _ h => .inl (.inr (.inr (.inl h))))
    outputExtent := out.symm ▸ slot_valid c d
    outputWrite := ?_
    outputInput := out.symm ▸ src.symm ▸ pairApart
    stackInput := child.symm ▸ src.symm ▸ stackSlot 1
    stackOutput := child.symm ▸ out.symm ▸ stackSlot d
    stackExponent := fun a h => exponentRO a (.inl h.1) h.2
    stackReturn := ?_
    stackOne := fun a h => oneRO a (.inl h.1) h.2
    stackPool := fun a h => poolRO a (.inl h.1) h.2
    outputExponent := fun a h => exponentRO a (.inr h.1) h.2
    outputReturn := fun a h => linkSlot d a ⟨link ▸ h.2, out ▸ h.1⟩
    outputPool := fun a h => poolRO a (.inr h.1) h.2
    outputOne := fun a h => oneRO a (.inr h.1) h.2
    inputAligned := src.symm ▸ slot_aligned c 1
    outputAligned := out.symm ▸ slot_aligned c d
    exponentAligned := expo.symm ▸ c.alignedExponent
    poolAligned := eqPool.symm ▸ c.alignedPool
    oneMatch := ctx.one
    poolMatch := ?_
    inverseMatch := ?_
    canonicalInput := ?_
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩ }
  · cases build with
    | mk adx =>
      letI : SqrtBuild := ⟨adx⟩
      cases adx <;> simp only [Bool.false_eq_true, if_false, if_true] at product ⊢ <;> rw [product] <;> exact ctx.loaded .multiply
  · cases build with
    | mk adx =>
      letI : SqrtBuild := ⟨adx⟩
      unfold BlsFpPow.X86_64.Standard.productArea
      cases adx <;> simp only [Bool.false_eq_true, if_false, if_true] at product ⊢ <;> rw [product] <;> exact c.codeValid .multiply
  · refine ⟨?_, fun a x w => (c.codeRights .power).separate a x.1 w.1⟩
    intro i fits
    have rights := (c.codeRights .power).code i fits
    exact ⟨rights.1, rights.2, .inl (.inl (caller_region_contains_offset _ (c.codeValid .power) i fits))⟩
  · cases build with
    | mk adx =>
      letI : SqrtBuild := ⟨adx⟩
      cases adx <;> simp only [Bool.false_eq_true, if_false, if_true] at product ⊢ <;> rw [product]
      all_goals
        refine ⟨?_, fun a x w => (c.codeRights .multiply).separate a x.1 w.1⟩
        intro i fits
        have rights := (c.codeRights .multiply).code i fits
        have owned := caller_region_contains_offset _ (c.codeValid .multiply) i fits
        refine ⟨rights.1, rights.2, .inl (.inr (.inl ?_))⟩
        unfold BlsFpPow.X86_64.Standard.productArea
        simp only [Bool.false_eq_true, if_false, if_true]
        rw [product]
        exact owned
  · intro a h
    have rights := c.stackRead a (rootRoom a (child ▸ h))
    exact ⟨rights.1, rights.2, .inr (.inl h)⟩
  · intro a h
    have rights := c.stackWrite a (rootRoom a (child ▸ h))
    exact ⟨rights.1, rights.2, .inl h⟩
  · refine narrow_read ⟨src.symm ▸ slot_valid c 1, fun a h => c.stackRead a (slot_inside c 1 a (src ▸ h))⟩ ?_
    intro a h
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inr ⟨h, fun hit => pairApart a ⟨out ▸ hit, src ▸ h⟩⟩))))))
  · have rights : Readable (BlsFpPow.X86_64.Standard.returnArea s) c.authority :=
      ⟨link.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by change 1008+8 ≤ 1264; decide),
        fun a h => c.stackRead a (edgeRoom a (link ▸ h))⟩
    exact narrow_read rights (fun a h => .inl (.inr (.inr (.inr (.inr (.inr (.inl h)))))))
  · intro a h
    have rights := c.stackWrite a (slot_inside c d a (out ▸ h))
    exact ⟨rights.1, rights.2, .inr h⟩
  · intro a h
    have frameHit : (powerFrame c.cpu).Contains a := child ▸ h.1
    have returnHit : (nestedReturn c.cpu).Contains a := link ▸ h.2
    exact regionSlices_disjoint _ 72 936 1008 8 (frame_valid c) (by decide) (by change 1008+8 ≤ 1264; decide)
      a ⟨frameHit, returnHit⟩
  · cases build with | mk adx => letI : SqrtBuild := ⟨adx⟩; cases adx <;> exact ctx.pool
  · cases build with
    | mk adx =>
      letI : SqrtBuild := ⟨adx⟩
      cases adx
      · simp only [Bool.false_eq_true, if_false]
        rw [Crypto.BlsFpSqrt.X86_64.Standard.standard_inverse_address]
        exact ctx.inverse
      · simp only [if_true]
        rw [Crypto.BlsFpSqrt.X86_64.Standard.adx_inverse_address]
        exact ctx.inverse
  · rw [src]; exact p.reduced

end Crypto.BlsFp2Sqrt.X86_64
