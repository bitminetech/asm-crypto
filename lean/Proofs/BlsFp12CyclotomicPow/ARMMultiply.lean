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
  stack : s.sp = (scratch c.cpu).base
  dst : s.readReg64 .x2 = (resultRegion c.cpu).base
  left : s.readReg64 .x0 = (scratch c.cpu).base
  right : s.readReg64 .x1 = (baseRegion c.cpu).base
  aligned : s.sp.toNat % 16 = 0
  stackAligned : s.spAligned = true
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0
  link : s.readReg64 .lr = base + 304#64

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


open Crypto.BlsFp12MulStandard.ARM64 (layout frame)

theorem multiply_stack {base : Word} {c : Invocation base} {s : Arm64.State} (ready : MultiplyReady c s) :
    frame s = slice (stack c.cpu) 0 2992 := by
  change (⟨s.sp - 2992#64, 2992⟩ : Region) = _
  rw [ready.stack, scratch_base]
  apply congrArg (fun p => Region.mk p 2992)
  change _ = c.cpu.sp - 3664#64 + 0#64
  bv_omega

noncomputable def multiply_invocation {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context c s) (ready : MultiplyReady c s)
    (canonical : isCanonical s.mem (scratch c.cpu).base) :
    BlsFp12MulStandard.ARM64.Invocation (multiplyBase base) := by
  have dst : (layout s).region .result = resultRegion c.cpu := by
    change whole (s.readReg64 .x2) = _
    rw [ready.dst]
    rfl
  have lhs : (layout s).region .input = scratch c.cpu := by
    change whole (s.readReg64 .x0) = _
    rw [ready.left]
    rfl
  have rhs : (layout s).region .other = baseRegion c.cpu := by
    change whole (s.readReg64 .x1) = _
    rw [ready.right]
    rfl
  have align : (multiplyBase base).toNat % 8 = 0 :=
    align_image_delta base c.alignedImage _ (by decide)
  have work := multiply_stack_inside c ready.stack
  have pools (p : Word) (h : BlsFp12MulStandard.ARM64.constantMember (multiplyBase base) p) :
      ∃ i, (constantRegion base i).Contains p := by
    rcases h with (h|h|⟨op,h⟩)|⟨op,h⟩
    · exact ⟨.multiplySquared,h⟩
    · exact ⟨.multiplyModulus,h⟩
    · exact ⟨.product (.multiply op),h⟩
    · exact ⟨.product op,h⟩
  refine {
    cpu := s, pc := ready.pc, live := ready.live, alignedBase := align
    validPool := fun i => c.constantsValid (.product i), alignedPool := c.productAligned
    alignedPC := by omega
    alignedSP := ready.stackAligned, alignedReturn := ready.returnAligned
    alignedInput := ?_, alignedOther := ?_, alignedOutput := ?_, stackAvailable := ?_
    validInput := lhs.symm ▸ scratch_valid c, validOutput := dst.symm ▸ c.resultValid
    validOther := rhs.symm ▸ c.baseValid
    inputOutput := ?_, otherOutput := ?_, inputStack := ?_, otherStack := ?_, outputStack := ?_
    validCode := fun i => c.codeValid (.multiply i)
    loaded := fun i => ctx.code (.multiply i)
    validConstants := c.constantsValid .multiplyModulus
    alignedConstants := (c.modulusValue false).2.2
    validSquare := c.constantsValid .multiplySquared
    noCodeWrite := ?_, noConstantWrite := ?_
    readInput := fun p h => ctx.readable p 1 (c.readStack p (scratch_inside c p (lhs ▸ h)))
    readOther := fun p h => ctx.readable p 1 (c.readBase p (rhs ▸ h))
    writeOutput := fun p h => ctx.writable p 1 (c.writeResult p (dst ▸ h))
    readOutput := fun p h => ctx.readable p 1 (c.readResult p (dst ▸ h))
    readStack := fun p h => ctx.readable p 1 (c.readStack p (work p h))
    writeStack := fun p h => ctx.writable p 1 (c.writeStack p (work p h))
    readConstants := ?_, canonical := ?_, canonicalOther := ?_
    constantValues := {
      moduli := ?_
      modulusValue := (congrArg pack (constant_words ctx .multiplyModulus 6
        (by exact (by decide : 8 * 6 ≤ 56)))).trans (c.modulusValue false).1
      inverseValue := (constant_inverse ctx .multiplyModulus (Nat.le_refl 56)).trans (c.modulusValue false).2.1
      squareValue := (congrArg pack (constant_words ctx .multiplySquared 12
        (by exact (by decide : 8 * 12 ≤ 96)))).trans (c.squaresValue false)
    }
  }
  · change (s.readReg64 .x0).toNat % 8 = 0
    rw [ready.left, ← ready.stack]
    have := ready.aligned
    omega
  · change (s.readReg64 .x1).toNat % 8 = 0
    rw [ready.right]; exact c.baseAligned
  · change (s.readReg64 .x2).toNat % 8 = 0
    rw [ready.dst]; exact c.resultAligned
  · rw [ready.stack]; exact stack_available c
  · rw [lhs,dst]
    exact fun p h => c.stackResult p ⟨scratch_inside c p h.1,h.2⟩
  · rw [rhs,dst]
    exact fun p h => c.resultBase p ⟨h.2,h.1⟩
  · rw [lhs, multiply_stack ready]
    exact fun p h => Crypto.BlsFp12Conjugate.slices_disjoint _ 0 2992 2992 576 c.stackValid
      (by decide) (by change _ ≤ 3664; decide) (by decide) (by decide) p ⟨h.2,h.1⟩
  · rw [rhs]; exact fun p h => c.stackBase p ⟨work p h.2, h.1⟩
  · rw [dst]; exact fun p h => c.stackResult p ⟨work p h.2, h.1⟩
  · intro p h hp
    obtain ⟨i, member⟩ := hp
    exact h.elim (fun hx => c.resultCode (.multiply i) p ⟨dst ▸ hx,member⟩)
      (fun hx => c.stackCode (.multiply i) p ⟨work p hx,member⟩)
  · intro p h hp
    obtain ⟨i, member⟩ := pools p hp
    exact h.elim (fun hx => c.resultConstants i p ⟨dst ▸ hx,member⟩)
      (fun hx => c.stackConstants i p ⟨work p hx,member⟩)
  · intro p hp
    obtain ⟨i, member⟩ := pools p hp
    exact ctx.readable p 1 (c.readConstants i p member)
  · intro i
    change (readFp6 s.mem (coefficientAt (s.readReg64 .x0) i)).canonical
    rw [ready.left]; exact canonical i
  · intro i
    change (readFp6 s.mem (coefficientAt (s.readReg64 .x1) i)).canonical
    rw [ready.right]; exact ctx.base_canonical i
  · intro op
    apply (scalar_at ctx (.product op) _).trans (c.productMatch op)
    cases op <;> try (rename_i k; cases k)
    all_goals first | exact Nat.le_refl 48 | exact (by decide : 48 ≤ 56)

end Crypto.BlsFp12CyclotomicPow.ARM64
