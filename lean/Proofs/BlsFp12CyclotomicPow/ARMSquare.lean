import Proofs.BlsFp12CyclotomicPow.ARMContext
import Proofs.BlsFp12Mul.ARMBorrowView

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word slice slice_valid)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_scoped restrict_byte_read restrict_byte_write code_view readWords_view)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)
open Crypto.BlsFp6Neg (readFp2 readFp6)
open Crypto.BlsFp12Mul (element isCanonical coefficientAt)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Kzg.FrMul (pack)

structure SquareReady {base : Word} (c : Invocation base) (s : Arm64.State) : Prop where
  pc : s.pc = squareBase base
  live : s.status = .Running
  stack : s.sp = (saveArea c.cpu).base
  dst : s.readReg64 .x0 = (resultRegion c.cpu).base
  src : s.readReg64 .x1 = (resultRegion c.cpu).base
  aligned : s.sp.toNat % 16 = 0
  stackAligned : s.spAligned = true
  returnAligned : (s.readReg64 .lr).toNat % 4 = 0

theorem align16_sub (p delta : Word) (a : p.toNat % 16 = 0) (b : delta.toNat % 16 = 0) :
    (p - delta).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  have hi := delta.isLt
  rw [show 2^64 - delta.toNat = 16 * (2^64 / 16 - delta.toNat / 16) by omega, Nat.add_mod, a]
  simp

theorem align16_mask (p : Word) (aligned : p.toNat % 16 = 0) :
    p &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change _ &&& (2^4-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

theorem constant_words {base : Word} {c : Invocation base} {s : Arm64.State}
    (ctx : Context c s) (i : Constant) (n : Nat) (room : 8 * n ≤ (constantRegion base i).bytes) :
    readWords s.mem (constantRegion base i) n = readWords c.cpu.mem (constantRegion base i) n := by
  let r := constantRegion base i
  change 8 * n ≤ r.bytes at room
  have good := c.constantsValid i
  have short : (BlsFp2Mul.ARM64.wordRegion r.base n).Valid := by
    change r.base.toNat + 8 * n ≤ 2^64
    change r.base.toNat + r.bytes ≤ 2^64 at good
    omega
  apply BlsFp2Mul.ARM64.readWords_of_cells _ _ short
  intro p safe
  change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + 8 * n at safe
  exact ctx.constants i p ⟨safe.1, by change _ < r.base.toNat + r.bytes; omega⟩

theorem constant_inverse {base : Word} {c : Invocation base} {s : Arm64.State}
    (ctx : Context c s) (i : Constant) (room : 56 ≤ (constantRegion base i).bytes) :
    s.mem.read64 ((constantRegion base i).base + 48#64) =
      c.cpu.mem.read64 ((constantRegion base i).base + 48#64) := by
  apply read64_eq_of_cells _
  intro k
  apply ctx.constants i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ (c.constantsValid i) _ (by have := k.isLt; omega)

macro "powSquareLength" : tactic =>
  `(tactic| simp only [BlsFp12CyclotomicSquare.ARM64.Image.program,
      BlsFp12CyclotomicSquare.ARM64.imageRegion, BlsFp2MulNr.ARM64.Image.program,
      BlsFp2MulNr.ARM64.imageRegion, BlsFp2Mul.ARM64.image, BlsFp2Mul.ARM64.codeRegion,
      BlsFp2Add.ARM64.program, BlsFp2Add.ARM64.imageRegion, BlsFp2Sub.ARM64.program,
      BlsFp2Sub.ARM64.imageRegion, BlsFpAdd.ARM64.program, BlsFpAdd.ARM64.imageRegion,
      BlsFpSub.ARM64.program, BlsFpSub.ARM64.imageRegion, Crypto.Poly1305.ARM64.routineImage,
      Crypto.HMACSHA256.ARM64.programAt] <;> decide +kernel)

set_option maxRecDepth 26000 in
private theorem square_text (base : Word) (i : BlsFp12CyclotomicSquare.ARM64.Image) :
    let program := BlsFp12CyclotomicSquare.ARM64.Image.program base i
    let region := BlsFp12CyclotomicSquare.ARM64.imageRegion base i
    program.base = region.base ∧ program.code.length = region.bytes := by
  refine ⟨?_, ?_⟩
  · cases i with
    | nonresidue child => cases child <;> rfl
    | _ => rfl
  · cases i with
    | nonresidue child => cases child <;> powSquareLength
    | _ => powSquareLength

noncomputable def square_invocation {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context c s) (ready : SquareReady c s)
    (canonical : isCanonical s.mem (resultRegion c.cpu).base) :
    BlsFp12CyclotomicSquare.ARM64.Invocation (squareBase base) := by
  let entry := squareBase base
  let area := BlsFp12CyclotomicSquare.ARM64.parameters entry s
  let child := view area s
  let layout := BlsFp12CyclotomicSquare.ARM64.layout child
  have dst : layout.resultRegion = resultRegion c.cpu := by
    change (⟨s.readReg64 .x0, 576⟩ : Region) = _
    rw [ready.dst]
    rfl
  have src : layout.inputRegion = resultRegion c.cpu := by
    change (⟨s.readReg64 .x1, 576⟩ : Region) = _
    rw [ready.src]
    rfl
  have same : layout.result = layout.input := ready.dst.trans ready.src.symm
  have inside : ∀ p, (BlsFp12CyclotomicSquare.ARM64.stack child).Contains p → (stack c.cpu).Contains p :=
    square_stack_inside c ready.stack
  have fits : (BlsFp12CyclotomicSquare.ARM64.stack child).Valid := by
    have eq : BlsFp12CyclotomicSquare.ARM64.stack child = slice (stack c.cpu) 1248 1248 := by
      change (⟨s.sp - 1248#64, 1248⟩ : Region) = _
      rw [ready.stack, save_base]
      apply congrArg (fun q => Region.mk q 1248)
      change c.cpu.sp - 96#64 - 1248#64 = c.cpu.sp - 2592#64 + 1248#64
      bv_omega
    rw [eq]
    exact slice_valid _ _ _ c.stackValid (by change _ ≤ 2592; decide) (by decide)
  have modValue := c.modulusValue true
  have squareVal := c.squaresValue true
  refine {
    cpu := child
    pc := ready.pc
    live := ready.live
    placed := ?_
    permissionScope := view_scoped area s.mem
    codeValid := fun i => c.codeValid (.square i)
    stackValid := fits
    inputValid := src.symm ▸ c.resultValid
    resultValid := dst.symm ▸ c.resultValid
    compatible := .inl same
    constantsValid := c.constantsValid .squareModulus
    squaredValid := c.constantsValid .squareSquared
    stackCode := fun i p h => c.stackCode (.square i) p ⟨inside p h.1, h.2⟩
    stackInput := fun p h => c.stackResult p ⟨inside p h.1, src ▸ h.2⟩
    stackResult := fun p h => c.stackResult p ⟨inside p h.1, dst ▸ h.2⟩
    stackConstants := fun p h => c.stackConstants .squareModulus p ⟨inside p h.1, h.2⟩
    stackSquared := fun p h => c.stackConstants .squareSquared p ⟨inside p h.1, h.2⟩
    resultCode := fun i p h => c.resultCode (.square i) p ⟨dst ▸ h.1, h.2⟩
    resultConstants := fun p h => c.resultConstants .squareModulus p ⟨dst ▸ h.1, h.2⟩
    resultSquared := fun p h => c.resultConstants .squareSquared p ⟨dst ▸ h.1, h.2⟩
    inputCanonical := ?_
    modulusValue := ?_
    inverseValue := ?_
    squareValue := ?_
    readConstants := fun p h => restrict_byte_read (.inl (.inr (.inl h))) (ctx.readable _ _ (c.readConstants .squareModulus p h))
    readSquared := fun p h => restrict_byte_read (.inl (.inr (.inr (.inl h)))) (ctx.readable _ _ (c.readConstants .squareSquared p h))
    readInput := fun p h => restrict_byte_read (.inr (.inl ((src.trans dst.symm) ▸ h))) (ctx.readable _ _ (c.readResult p (src ▸ h)))
    readStack := fun p h => restrict_byte_read (.inr (.inr h)) (ctx.readable _ _ (c.readStack p (inside p h)))
    writeStack := fun p h => restrict_byte_write (.inr h) (ctx.writable _ _ (c.writeStack p (inside p h)))
    writeResult := fun p h => restrict_byte_write (.inl h) (ctx.writable _ _ (c.writeResult p (dst ▸ h)))
    constantsAligned := modValue.2.2
    stackAligned := ready.stackAligned
    saveAligned := align16_mask _ (align16_sub _ _ ready.aligned (by decide))
    workAligned := align16_sub _ _ ready.aligned (by decide)
    inputAligned := by change (s.readReg64 .x1).toNat % 8 = 0; rw [ready.src]; exact c.resultAligned
    resultAligned := by change (s.readReg64 .x0).toNat % 8 = 0; rw [ready.dst]; exact c.resultAligned
    returnAligned := ready.returnAligned
  }
  · intro i
    apply code_view (ctx.code (.square i))
    intro k hk
    refine .inl (.inl ⟨i, ?_⟩)
    obtain ⟨address, extent⟩ := square_text entry i
    change (BlsFp12CyclotomicSquare.ARM64.imageRegion entry i).Contains
      ((BlsFp12CyclotomicSquare.ARM64.Image.program entry i).base + BitVec.ofNat 64 k)
    change k < (BlsFp12CyclotomicSquare.ARM64.Image.program entry i).code.length at hk
    rw [address]
    exact caller_region_contains_offset _ (c.codeValid (.square i)) _ (extent ▸ hk)
  · intro i
    have address : (BlsFp12CyclotomicSquare.Operand.input i).address layout =
        (resultRegion c.cpu).base + BitVec.ofNat 64 (96 * i.val) := by
      change s.readReg64 .x1 + BitVec.ofNat 64 (96 * i.val) = _
      rw [ready.src]
    change (readFp2 child.mem ((BlsFp12CyclotomicSquare.Operand.input i).address layout)).canonical
    rw [address, view_mem, Crypto.BlsFp6Mul.RISCV64.view_read_coefficients]
    have coeff0 := canonical 0
    have coeff1 := canonical 1
    change (readFp6 s.mem (coefficientAt (resultRegion c.cpu).base 0)).canonical at coeff0
    rw [show coefficientAt (resultRegion c.cpu).base 0 = (resultRegion c.cpu).base by simp [coefficientAt]] at coeff0
    fin_cases i
    · have zero := coeff0.1
      change (readFp2 s.mem ((resultRegion c.cpu).base + 0#64)).canonical at zero
      simpa using zero
    · exact coeff0.2.1
    · exact coeff0.2.2
    · have zero := coeff1.1
      change (readFp2 s.mem ((resultRegion c.cpu).base + 288#64 + 0#64)).canonical at zero
      simpa using zero
    · simpa only [BlsFp6Neg.readFp6, BlsFp6Neg.gatherFp6, BlsFp6Neg.coefficientRegion,
        BlsFp6Neg.coefficientOffset, coefficientAt, BitVec.add_assoc] using coeff1.2.1
    · simpa only [BlsFp6Neg.readFp6, BlsFp6Neg.gatherFp6, BlsFp6Neg.coefficientRegion,
        BlsFp6Neg.coefficientOffset, coefficientAt, BitVec.add_assoc] using coeff1.2.2
  · exact (congrArg pack (readWords_view area s.mem _ 6)).trans
      ((congrArg pack (constant_words ctx .squareModulus 6 (by change _ ≤ 56; decide))).trans modValue.1)
  · exact (restricted_read64 area s.mem _).trans
      ((constant_inverse ctx .squareModulus (by change _ ≤ 56; decide)).trans modValue.2.1)
  · exact (congrArg pack (readWords_view area s.mem _ 12)).trans
      ((congrArg pack (constant_words ctx .squareSquared 12 (by change _ ≤ 96; decide))).trans squareVal)

theorem square_invocation_cpu {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context c s) (ready : SquareReady c s)
    (canonical : isCanonical s.mem (resultRegion c.cpu).base) :
    (square_invocation c ctx ready canonical).cpu =
      view (BlsFp12CyclotomicSquare.ARM64.parameters (squareBase base) s) s := rfl

end Crypto.BlsFp12CyclotomicPow.ARM64
