import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.BlsFp12Square.ARMChildResult
import Proofs.BlsFp12Mul.Values
import Proofs.BlsFp6Mul.ARMSerial

namespace Crypto.BlsFp12Square.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_pc view_sp view_reg view_scoped code_view
  restrict_byte_read restrict_byte_write readWords_view readFp6_view)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsFp6Neg (readFp6 fullRegion)
open Crypto.BlsFp6Mul (toFp6 fromFp6)
open Crypto.BlsFp12Mul (decode_canonical)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.HMACSHA256.ARM64 (savedRegister)

set_option maxRecDepth 20000 in
private theorem mul_text (base : Word) (i : BlsFp6Mul.ARM64.Image) :
    let p := i.program base
    let r := BlsFp6Mul.ARM64.imageRegion base i
    p.base = r.base ∧ p.code.length = r.bytes := by
  refine ⟨?_, ?_⟩
  · cases i <;> rfl
  · cases i <;>
      simp only [BlsFp6Mul.ARM64.Image.program, BlsFp6Mul.ARM64.imageRegion,
        BlsFp2Mul.ARM64.image, BlsFp2Mul.ARM64.codeRegion,
        BlsFp2Add.ARM64.program, BlsFp2Add.ARM64.imageRegion,
        BlsFp2Sub.ARM64.program, BlsFp2Sub.ARM64.imageRegion,
        BlsFp2MulNr.ARM64.Image.program, BlsFpAdd.ARM64.program, BlsFpSub.ARM64.program,
        Crypto.Poly1305.ARM64.routineImage, Crypto.HMACSHA256.ARM64.programAt] <;> decide +kernel

private theorem mod16_sub (p delta : Word) (a : p.toNat % 16 = 0) (b : delta.toNat % 16 = 0) :
    (p - delta).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  have hi := delta.isLt
  rw [show 2^64 - delta.toNat = 16 * (2^64 / 16 - delta.toNat / 16) by omega, Nat.add_mod, a]
  simp

private theorem align_mask (p : Word) (aligned : p.toNat % 16 = 0) : p &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change _ &&& (2^4-1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

private theorem child_stack {base : Word} (c : Invocation base) {s : Arm64.State}
    (sp : s.sp = (layout c.cpu).scratch) :
    BlsFp6Mul.ARM64.stack s = (layout c.cpu).child := by
  change (⟨s.sp - 1248#64, 1248⟩ : Region) = ⟨c.cpu.sp - 2208#64 + 0#64, 1248⟩
  rw [sp]
  congr 1
  change c.cpu.sp - 960#64 - 1248#64 = c.cpu.sp - 2208#64 + 0#64
  bv_omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8500000 in
noncomputable def multiply_invocation {base : Word} (c : Invocation base) {s : Arm64.State}
    (i : Fin 3) (a b : Operand) (here : Located base c.cpu s ⟨.scratch i, .multiply a b⟩)
    (loaded : Loaded base s) (ctx : Context base c.cpu s)
    (ca : (readFp6 s.mem (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 s.mem (b.address (layout c.cpu))).canonical) :
    BlsFp6Mul.ARM64.Invocation (base + BitVec.ofInt 64 arm64MulDelta) := by
  let entry := base + BitVec.ofInt 64 arm64MulDelta
  let area := BlsFp6Mul.ARM64.parameters entry s
  let child := view area s
  have stack : BlsFp6Mul.ARM64.stack child = (layout c.cpu).child := child_stack c here.stack
  have dest : (BlsFp6Mul.ARM64.layout child).result = workAt (layout c.cpu) i := here.output
  have lhs : (BlsFp6Mul.ARM64.layout child).left = a.address (layout c.cpu) := here.first
  have rhs : (BlsFp6Mul.ARM64.layout child).right = b.address (layout c.cpu) := here.second b rfl
  have aligned : child.sp.toNat % 16 = 0 := by
    rw [view_sp, here.stack]
    exact c.workAligned
  have permitsOperand (p : Word)
      (input : (fullRegion (BlsFp6Mul.ARM64.layout child).left).Contains p ∨
        (fullRegion (BlsFp6Mul.ARM64.layout child).right).Contains p) : area.protected p := by
    by_cases output : (fullRegion (BlsFp6Mul.ARM64.layout child).result).Contains p
    · exact .inr (.inl output)
    · exact .inl (.inr (.inr (.inr ⟨input, output⟩)))
  have childFits : (BlsFp6Mul.ARM64.stack child).Valid := stack.symm ▸ child_valid c
  refine {
    cpu := child
    pc := here.pc
    live := here.live
    placed := ?_
    permissionScope := view_scoped area s.mem
    codeValid := fun j => c.codeValid (.multiply j)
    stackValid := childFits
    leftValid := by rw [lhs]; exact operand_valid (layout_valid c) a
    rightValid := by rw [rhs]; exact operand_valid (layout_valid c) b
    resultValid := by rw [dest]; exact work_valid (layout_valid c) i
    constantsValid := c.constantsValid
    squaredValid := c.squaredValid
    stackCode := ?_
    stackLeft := by rw [stack, lhs]; exact child_separate c a
    stackRight := by rw [stack, rhs]; exact child_separate c b
    stackResult := by rw [stack, dest]; exact child_separate c (.scratch i)
    stackConstants := ?_
    stackSquared := ?_
    resultCode := by intro j; rw [dest]; exact result_code c (.scratch i) (.multiply j)
    resultConstants := by rw [dest]; exact result_constants c (.scratch i)
    resultSquared := by rw [dest]; exact result_squared c (.scratch i)
    aliasLeft := by rw [dest, lhs]; exact scratch_alias c i a
    aliasRight := by rw [dest, rhs]; exact scratch_alias c i b
    leftCanonical := ?_
    rightCanonical := ?_
    modulusValue := ?_
    inverseValue := ?_
    squareValue := ?_
    readConstants := fun p held => restrict_byte_read (.inl (.inr (.inl held))) (ctx.readable p 1 (c.readConstants p held))
    readSquared := fun p held => restrict_byte_read (.inl (.inr (.inr (.inl held)))) (ctx.readable p 1 (c.readSquared p held))
    readLeft := ?_
    readRight := ?_
    readStack := ?_
    writeStack := ?_
    writeResult := ?_
    stackAligned := ?_
    saveAligned := align_mask _ (mod16_sub _ _ aligned (by decide))
    workAligned := mod16_sub _ _ aligned (by decide)
    leftAligned := by rw [lhs]; exact area_aligned c a
    rightAligned := by rw [rhs]; exact area_aligned c b
    resultAligned := by rw [dest]; exact area_aligned c (.scratch i)
    returnAligned := here.link
  }
  · intro j
    have physical : (j.program entry).CodeLoaded s.mem := loaded.images (.multiply j)
    apply code_view physical
    intro k hk
    apply Or.inl
    apply Or.inl
    refine ⟨j, ?_⟩
    obtain ⟨address, extent⟩ := mul_text entry j
    rw [address]
    exact caller_region_contains_offset _ (c.codeValid (.multiply j)) _ (extent ▸ hk)
  · intro j
    rw [stack]
    exact fun p hit => c.stackCode (.multiply j) p ⟨child_inside c p hit.1, hit.2⟩
  · rw [stack]
    exact fun p hit => c.stackConstants p ⟨child_inside c p hit.1, hit.2⟩
  · rw [stack]
    exact fun p hit => c.stackSquared p ⟨child_inside c p hit.1, hit.2⟩
  · have eq : readFp6 child.mem (BlsFp6Mul.ARM64.layout child).left =
        readFp6 s.mem (a.address (layout c.cpu)) :=
      (readFp6_view area s.mem _).trans (congrArg (readFp6 s.mem) lhs)
    exact (congrArg (fun x : BlsFp6Neg.Coefficients => BlsFp6Mul.canonical x.bytes) eq).mpr ((decode_canonical (readFp6 s.mem (a.address (layout c.cpu)))).mpr ca)
  · have eq : readFp6 child.mem (BlsFp6Mul.ARM64.layout child).right =
        readFp6 s.mem (b.address (layout c.cpu)) :=
      (readFp6_view area s.mem _).trans (congrArg (readFp6 s.mem) rhs)
    exact (congrArg (fun x : BlsFp6Neg.Coefficients => BlsFp6Mul.canonical x.bytes) eq).mpr ((decode_canonical (readFp6 s.mem (b.address (layout c.cpu)))).mpr cb)
  · exact (congrArg Crypto.Kzg.FrMul.pack (readWords_view area s.mem _ 6)).trans ctx.modulus
  · exact (restricted_read64 area s.mem _).trans ctx.inverse
  · exact (congrArg Crypto.Kzg.FrMul.pack (readWords_view area s.mem _ 12)).trans ctx.square
  · intro p hit
    exact restrict_byte_read (permitsOperand p (.inl hit)) (area_read c ctx a p (lhs ▸ hit))
  · intro p hit
    exact restrict_byte_read (permitsOperand p (.inr hit)) (area_read c ctx b p (rhs ▸ hit))
  · intro p hit
    exact restrict_byte_read (.inr (.inr hit)) (ctx.readable p 1 (c.readStack p (child_inside c p (stack ▸ hit))))
  · intro p hit
    exact restrict_byte_write (.inr hit) (write_ok ctx p 1 (c.writeStack p (child_inside c p (stack ▸ hit))))
  · intro p hit
    exact restrict_byte_write (.inl hit) (area_write c ctx (.scratch i) p (show (fullRegion (workAt (layout c.cpu) i)).Contains p from dest ▸ hit))
  · change (child.sp &&& 15#64 == 0#64) = true
    rw [align_mask _ aligned]
    rfl

end Crypto.BlsFp12Square.ARM64
