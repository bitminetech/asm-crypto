import Proofs.BlsFp12CyclotomicPow.ARMSquareRun
import Proofs.BlsFp12Mul.ARMBorrowView

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 6400000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word slice slice_valid)
open Crypto.BlsFp12Mul (element isCanonical coefficientAt coefficient_inside coefficient_valid fp6_bytes_agree whole)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_scoped restrict_byte_read restrict_byte_write code_view
  readWords_view readFp6_view)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.Kzg.FrMul (pack)

structure MultiplyReady {base : Word} (c : Invocation base) (s : Arm64.State) : Prop where
  pc : s.pc = multiplyBase base
  live : s.status = .Running
  stack : s.sp = (saveArea c.cpu).base
  dst : s.readReg64 .x0 = (resultRegion c.cpu).base
  left : s.readReg64 .x1 = (resultRegion c.cpu).base
  right : s.readReg64 .x2 = (baseRegion c.cpu).base
  aligned : s.sp.toNat % 16 = 0
  stackAligned : s.spAligned = true
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0

macro "powMultiplyLength" : tactic =>
  `(tactic| simp only [BlsFp12Mul.ARM64.Image.program, BlsFp12Mul.ARM64.imageRegion,
      BlsFp6Mul.ARM64.Image.program, BlsFp6Mul.ARM64.imageRegion,
      BlsFp6MulV.ARM64.Image.program, BlsFp6MulV.ARM64.imageRegion,
      BlsFp6Add.ARM64.program, BlsFp6Add.ARM64.imageRegion, BlsFp6Sub.ARM64.program,
      BlsFp6Sub.ARM64.imageRegion, BlsFp2MulNr.ARM64.Image.program, BlsFp2MulNr.ARM64.imageRegion,
      BlsFp2Mul.ARM64.image, BlsFp2Mul.ARM64.codeRegion, BlsFp2Add.ARM64.program,
      BlsFp2Add.ARM64.imageRegion, BlsFp2Sub.ARM64.program, BlsFp2Sub.ARM64.imageRegion,
      BlsFpAdd.ARM64.program, BlsFpAdd.ARM64.imageRegion, BlsFpSub.ARM64.program,
      BlsFpSub.ARM64.imageRegion, Crypto.Poly1305.ARM64.routineImage,
      Crypto.HMACSHA256.ARM64.programAt] <;> decide +kernel)

private theorem multiply_text (base : Word) (i : BlsFp12Mul.ARM64.Image) :
    let program := BlsFp12Mul.ARM64.Image.program i base
    let region := BlsFp12Mul.ARM64.imageRegion base i
    program.base = region.base ∧ program.code.length = region.bytes := by
  refine ⟨?_, ?_⟩
  · cases i with
    | multiply child => cases child <;> rfl
    | rotation child =>
      cases child with
      | wrapper => rfl
      | child leaf => cases leaf <;> rfl
    | _ => rfl
  · cases i with
    | multiply child => cases child <;> powMultiplyLength
    | rotation child =>
      cases child with
      | wrapper => powMultiplyLength
      | child leaf => cases leaf <;> powMultiplyLength
    | _ => powMultiplyLength

theorem Context.base_canonical {base : Word} {c : Invocation base} {s : Arm64.State} (ctx : Context c s) :
    isCanonical s.mem (baseRegion c.cpu).base := by
  intro i
  have eq : readFp6 s.mem (coefficientAt (baseRegion c.cpu).base i) =
      readFp6 c.cpu.mem (coefficientAt (baseRegion c.cpu).base i) := by
    apply fp6_bytes_agree _ _ (coefficient_valid c.baseValid i)
    intro p inside
    have source := coefficient_inside c.baseValid i p inside
    exact ctx.frame p (fun hit => hit.elim (fun dst => c.resultBase p ⟨dst, source⟩)
      (fun stk => c.stackBase p ⟨stk, source⟩))
  exact eq.symm ▸ c.baseCanonical i

noncomputable def multiply_invocation {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context c s) (ready : MultiplyReady c s)
    (canonical : isCanonical s.mem (resultRegion c.cpu).base) :
    BlsFp12Mul.ARM64.Invocation (multiplyBase base) := by
  let entry := multiplyBase base
  let area := BlsFp12Mul.ARM64.parameters entry s
  let child := view area s
  let layout := BlsFp12Mul.ARM64.layout child
  have dst : whole layout.result = resultRegion c.cpu := congrArg whole ready.dst
  have left : whole layout.left = resultRegion c.cpu := congrArg whole ready.left
  have right : whole layout.right = baseRegion c.cpu := congrArg whole ready.right
  have same : layout.result = layout.left := ready.dst.trans ready.left.symm
  have inside : ∀ p, (BlsFp12Mul.ARM64.stack child).Contains p → (stack c.cpu).Contains p :=
    multiply_stack_inside c ready.stack
  have fits : (BlsFp12Mul.ARM64.stack child).Valid := by
    have eq : BlsFp12Mul.ARM64.stack child = slice (stack c.cpu) 0 2496 := by
      change (⟨s.sp - 2496#64, 2496⟩ : Region) = _
      rw [ready.stack, save_base]
      apply congrArg (fun q => Region.mk q 2496)
      change c.cpu.sp - 96#64 - 2496#64 = c.cpu.sp - 2592#64 + 0#64
      bv_omega
    rw [eq]
    exact slice_valid _ _ _ c.stackValid (by change _ ≤ 2592; decide) (by decide)
  have modValue := c.modulusValue false
  have squareVal := c.squaresValue false
  refine {
    cpu := child
    pc := ready.pc
    live := ready.live
    placed := ?_
    permissionScope := view_scoped area s.mem
    codeValid := fun i => c.codeValid (.multiply i)
    stackValid := fits
    leftValid := left.symm ▸ c.resultValid
    rightValid := right.symm ▸ c.baseValid
    resultValid := dst.symm ▸ c.resultValid
    constantsValid := c.constantsValid .multiplyModulus
    squaredValid := c.constantsValid .multiplySquared
    stackCode := fun i p h => c.stackCode (.multiply i) p ⟨inside p h.1, h.2⟩
    stackLeft := fun p h => c.stackResult p ⟨inside p h.1, left ▸ h.2⟩
    stackRight := fun p h => c.stackBase p ⟨inside p h.1, right ▸ h.2⟩
    stackResult := fun p h => c.stackResult p ⟨inside p h.1, dst ▸ h.2⟩
    stackConstants := fun p h => c.stackConstants .multiplyModulus p ⟨inside p h.1, h.2⟩
    stackSquared := fun p h => c.stackConstants .multiplySquared p ⟨inside p h.1, h.2⟩
    resultCode := fun i p h => c.resultCode (.multiply i) p ⟨dst ▸ h.1, h.2⟩
    resultConstants := fun p h => c.resultConstants .multiplyModulus p ⟨dst ▸ h.1, h.2⟩
    resultSquared := fun p h => c.resultConstants .multiplySquared p ⟨dst ▸ h.1, h.2⟩
    aliasLeft := .inl same
    aliasRight := .inr (fun p h => c.resultBase p ⟨dst ▸ h.1, right ▸ h.2⟩)
    leftCanonical := ?_
    rightCanonical := ?_
    modulusValue := ?_
    inverseValue := ?_
    squareValue := ?_
    readConstants := fun p h => restrict_byte_read (.inl (.inr (.inl h))) (ctx.readable _ _ (c.readConstants .multiplyModulus p h))
    readSquared := fun p h => restrict_byte_read (.inl (.inr (.inr (.inl h)))) (ctx.readable _ _ (c.readConstants .multiplySquared p h))
    readLeft := fun p h => restrict_byte_read (.inr (.inl ((left.trans dst.symm) ▸ h))) (ctx.readable _ _ (c.readResult p (left ▸ h)))
    readRight := by
      intro p h
      apply restrict_byte_read _ (ctx.readable _ _ (c.readBase p (right ▸ h)))
      refine Or.inl (Or.inr (Or.inr (Or.inr ⟨Or.inr h, ?_⟩)))
      intro hit
      exact c.resultBase p ⟨dst ▸ hit, right ▸ h⟩
    readStack := fun p h => restrict_byte_read (.inr (.inr h)) (ctx.readable _ _ (c.readStack p (inside p h)))
    writeStack := fun p h => restrict_byte_write (.inr h) (ctx.writable _ _ (c.writeStack p (inside p h)))
    writeResult := fun p h => restrict_byte_write (.inl h) (ctx.writable _ _ (c.writeResult p (dst ▸ h)))
    constantsAligned := modValue.2.2
    stackAligned := ready.stackAligned
    saveAligned := align16_mask _ (align16_sub _ _ ready.aligned (by decide))
    workAligned := align16_sub _ _ ready.aligned (by decide)
    leftAligned := by change (s.readReg64 .x1).toNat % 8 = 0; rw [ready.left]; exact c.resultAligned
    rightAligned := by change (s.readReg64 .x2).toNat % 8 = 0; rw [ready.right]; exact c.baseAligned
    resultAligned := by change (s.readReg64 .x0).toNat % 8 = 0; rw [ready.dst]; exact c.resultAligned
    returnAligned := ready.returnAligned
  }
  · intro i
    apply code_view (ctx.code (.multiply i))
    intro k hk
    refine .inl (.inl ⟨i, ?_⟩)
    obtain ⟨address, extent⟩ := multiply_text entry i
    change (BlsFp12Mul.ARM64.imageRegion entry i).Contains
      ((BlsFp12Mul.ARM64.Image.program i entry).base + BitVec.ofNat 64 k)
    change k < (BlsFp12Mul.ARM64.Image.program i entry).code.length at hk
    rw [address]
    exact caller_region_contains_offset _ (c.codeValid (.multiply i)) _ (extent ▸ hk)
  · intro i
    change (readFp6 child.mem (coefficientAt (s.readReg64 .x1) i)).canonical
    rw [view_mem, readFp6_view, ready.left]
    exact canonical i
  · intro i
    change (readFp6 child.mem (coefficientAt (s.readReg64 .x2) i)).canonical
    rw [view_mem, readFp6_view, ready.right]
    exact ctx.base_canonical i
  · exact (congrArg pack (readWords_view area s.mem _ 6)).trans
      ((congrArg pack (constant_words ctx .multiplyModulus 6 (by change _ ≤ 56; decide))).trans modValue.1)
  · exact (restricted_read64 area s.mem _).trans
      ((constant_inverse ctx .multiplyModulus (by change _ ≤ 56; decide)).trans modValue.2.1)
  · exact (congrArg pack (readWords_view area s.mem _ 12)).trans
      ((congrArg pack (constant_words ctx .multiplySquared 12 (by change _ ≤ 96; decide))).trans squareVal)

theorem multiply_invocation_cpu {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context c s) (ready : MultiplyReady c s)
    (canonical : isCanonical s.mem (resultRegion c.cpu).base) :
    (multiply_invocation c ctx ready canonical).cpu =
      view (BlsFp12Mul.ARM64.parameters (multiplyBase base) s) s := rfl

end Crypto.BlsFp12CyclotomicPow.ARM64
