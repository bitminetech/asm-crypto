import Proofs.BlsFp12CyclotomicSquareStandard.ARMContext
import Proofs.BlsFp2MulStandard.ARMFinish
import Proofs.BlsPsi.ARMMulChild
import Proofs.BlsFp6Mul.ARMLeafMul

namespace Crypto.BlsFp12CyclotomicSquareStandard.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsFp6Mul (reduced product_reference)
open Crypto.BlsFp6Mul.ARM64 (packed_words packed_coefficients encoded_representation)
open Crypto.Kzg.FrMul (pack)

private abbrev MultiplyInvocation := Crypto.BlsFp2MulStandard.ARM64.Invocation

def multiplyBase (base : Address) : Address := childBase base arm64MulDelta

open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

theorem pool_fields {base : Address} (c : Invocation base) {s : State} (ctx : Context base c.cpu s)
    (pool : Region) (valid : pool.Valid) (size : pool.bytes = 56)
    (held : ∀ p, pool.Contains p → constantMember base p) :
    Crypto.BlsFpNeg.ARM64.readWords s.mem pool.base = Crypto.BlsFpNeg.ARM64.readWords c.cpu.mem pool.base ∧
      s.mem.read64 (pool.base + 48#64) = c.cpu.mem.read64 (pool.base + 48#64) := by
  constructor
  · have fit : (⟨pool.base, 48⟩ : Region).Valid := by
      change pool.base.toNat + pool.bytes ≤ 2^64 at valid
      change pool.base.toNat + 48 ≤ 2^64
      omega
    apply read_field_agree _ fit
    intro p h
    apply ctx.constants p ∘ held p
    change pool.base.toNat ≤ p.toNat ∧ p.toNat < pool.base.toNat + pool.bytes
    change pool.base.toNat ≤ p.toNat ∧ p.toNat < pool.base.toNat + 48 at h
    exact ⟨h.1, by have := h.2; omega⟩
  · apply read64_eq_of_cells _
    intro i
    apply ctx.constants _ ∘ held _
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by have := i.isLt; omega)

set_option maxHeartbeats 4000000 in
def multiply_invocation {base : Address} (c : Invocation base) {s : State} {offset : Nat}
    (i : Fin 11) (a b : Operand) (here : Entered base c.cpu s ⟨i, .multiply a b⟩ offset)
    (ctx : Context base c.cpu s) (freshA : Operand.work i ≠ a) (freshB : Operand.work i ≠ b)
    (canonA : reduced (read (layout c.cpu) s.mem a)) (canonB : reduced (read (layout c.cpu) s.mem b)) :
    MultiplyInvocation (multiplyBase base) := by
  let l := layout c.cpu
  let output := Operand.work i
  have x2 := here.argument2 output rfl
  have x0 := here.argument0 a rfl
  have x1 := here.argument1 b rfl
  have dst : Crypto.BlsFp2MulStandard.ARM64.result s = output.region l := by
    change (⟨s.readReg64 .x2, 96⟩ : Region) = _
    rw [x2]
    rfl
  have left : Crypto.BlsFp2MulStandard.ARM64.left s = a.region l := by
    change (⟨s.readReg64 .x0, 96⟩ : Region) = _
    rw [x0]
    rfl
  have right : Crypto.BlsFp2MulStandard.ARM64.right s = b.region l := by
    change (⟨s.readReg64 .x1, 96⟩ : Region) = _
    rw [x1]
    rfl
  have stack : Crypto.BlsFp2MulStandard.ARM64.stackRegion s = childFrame s 384 := rfl
  have valid := valid_layout c
  have writ p (h : (output.region l).Contains p) : (scope base c.cpu).exclusive p :=
    writable_op c output (Operand.work_writable i) p h
  have inside p (h : (Crypto.BlsFp2MulStandard.ARM64.stackRegion s).Contains p) :
      (scope base c.cpu).exclusive p :=
    .inr (child_inside c p (child_frame_inside c here.pointers 384 (by decide) (by decide) p (stack ▸ h)))
  have separate (op : Operand) (p : Address)
      (h : (Crypto.BlsFp2MulStandard.ARM64.stackRegion s).Contains p ∧ (op.region l).Contains p) : False :=
    Operand.outsideChild valid op h.2 (child_frame_inside c here.pointers 384 (by decide) (by decide) p (stack ▸ h.1))
  have pool (p : Address) (h : (Crypto.BlsFp2MulStandard.ARM64.constants (multiplyBase base)).Contains p) :
      constantMember base p := .inr (.inl h)
  have constant := pool_fields c ctx (constantPool base) c.poolValid rfl pool
  let modulusAddr := (constantPool base).base
  have aValue : Crypto.BlsFp2Mul.ARM64.values s.mem (a.address l) = read l s.mem a :=
    packed_coefficients _ _
  have bValue : Crypto.BlsFp2Mul.ARM64.values s.mem (b.address l) = read l s.mem b :=
    packed_coefficients _ _
  refine {
    cpu := s
    pc := here.pc
    running := here.live
    codeLoaded := ctx.loaded .multiply
    codeValid := c.validCode .multiply
    constantsValid := c.poolValid
    squaredValid := c.validSquare
    leftValid := left.symm ▸ a.valid valid
    rightValid := right.symm ▸ b.valid valid
    resultValid := dst.symm ▸ output.valid valid
    stackValid := stack.symm ▸ child_frame_valid c here.pointers 384 (by decide) (by decide)
    leftAlias := by rw [dst, left]; exact Operand.disjoint valid freshA
    rightAlias := by rw [dst, right]; exact Operand.disjoint valid freshB
    stackCode := fun p h => c.noCodeWrite p (inside p h.1) ⟨.multiply, h.2⟩
    stackConstant := fun p h => c.noConstantWrite p (inside p h.1) (pool p h.2)
    stackSquared := fun p h => c.noConstantWrite p (inside p h.1) (.inl h.2)
    stackLeft := by rw [left]; exact separate a
    stackRight := by rw [right]; exact separate b
    stackOutput := by rw [dst]; exact separate output
    outputCode := by rw [dst]; exact fun p h => c.noCodeWrite p (writ p h.1) ⟨.multiply, h.2⟩
    outputConstants := by rw [dst]; exact fun p h => c.noConstantWrite p (writ p h.1) (pool p h.2)
    outputSquared := by rw [dst]; exact fun p h => c.noConstantWrite p (writ p h.1) (.inl h.2)
    stackAlignment := ?_
    resultAlignment := by rw [dst]; exact address_aligned c output
    leftAlignment := by rw [left]; exact address_aligned c a
    rightAlignment := by rw [right]; exact address_aligned c b
    linkAlignment := here.linkAligned
    readLeft := by rw [left]; exact ctx.readOperand c a
    readRight := by rw [right]; exact ctx.readOperand c b
    readPool := fun p h => ctx.read p (c.readConstants p (pool p h))
    readSquare := fun p h => ctx.read p (c.readConstants p (.inl h))
    writeOutput := by rw [dst]; exact ctx.writeOperand c output (Operand.work_writable i)
    readStack := fun p h => ctx.read p (c.readStack p (child_inside c p
      (child_frame_inside c here.pointers 384 (by decide) (by decide) p (stack ▸ h))))
    writeStack := fun p h => ctx.write p (c.writeStack p (child_inside c p
      (child_frame_inside c here.pointers 384 (by decide) (by decide) p (stack ▸ h))))
    leftLow := ?_
    leftHigh := ?_
    rightLow := ?_
    rightHigh := ?_
    modulusValue := ?_
    inverseValue := ?_
    squareValue := ?_ }
  · change (s.sp - 384#64) &&& 15#64 = 0#64
    exact Crypto.BlsFpToBytes.ARM64.stack_aligned_sub _ _ (eq_of_beq (work_aligned c here.pointers)) (by decide)
  · rw [left]; exact (congrArg (fun pair => pair.1 < Crypto.BlsFpNeg.modulus) aValue).mpr canonA.1
  · rw [left]; exact (congrArg (fun pair => pair.2 < Crypto.BlsFpNeg.modulus) aValue).mpr canonA.2
  · rw [right]; exact (congrArg (fun pair => pair.1 < Crypto.BlsFpNeg.modulus) bValue).mpr canonB.1
  · rw [right]; exact (congrArg (fun pair => pair.2 < Crypto.BlsFpNeg.modulus) bValue).mpr canonB.2
  · change pack (Crypto.BlsFp2Mul.ARM64.readWords s.mem modulusAddr 6) = _
    rw [packed_words, show modulusAddr = (constantPool base).base from rfl, constant.1, c.poolModulus]
    decide +kernel
  · change s.mem.read64 (modulusAddr + 48#64) = _
    exact constant.2.trans c.poolInverse
  · have same := Crypto.BlsFp2Mul.ARM64.readWords_of_cells _ _ c.validSquare
      (fun p held => ctx.constants p (.inl held))
    exact (congrArg pack same).trans c.squareValue

attribute [local irreducible] runDecoded

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 19000 in
theorem multiply_run {base : Address} (c : Invocation base) {s : State} {offset}
    (i : Fin 11) (a b : Operand) (here : Entered base c.cpu s ⟨i, .multiply a b⟩ offset)
    (ctx : Context base c.cpu s) (freshA : Operand.work i ≠ a) (freshB : Operand.work i ≠ b)
    (canonA : reduced (read (layout c.cpu) s.mem a)) (canonB : reduced (read (layout c.cpu) s.mem b)) :
    let out := runDecoded Crypto.BlsFp2MulStandard.ARM64.code s
    ∃ events, ChildResult base c.cpu s out ⟨i, .multiply a b⟩ events ∧
      Replay (imageAt base .multiply) s Crypto.BlsFp2MulStandard.ARM64.code events out := by
  let child := multiply_invocation c i a b here ctx freshA freshB canonA canonB
  let out := runDecoded Crypto.BlsFp2MulStandard.ARM64.code s
  have cpu : child.cpu = s := rfl
  have effect := Crypto.BlsPsi.ARM64.mul_effect_at child
  rw [cpu] at effect
  have x2 := here.argument2 (.work i) rfl
  have x0 := here.argument0 a rfl
  have x1 := here.argument1 b rfl
  have answer := effect.value
  change (Crypto.BlsFp6Neg.readFp2 out.mem (s.readReg64 .x2)).values =
    Crypto.BlsFp6Mul.product (Crypto.BlsFp6Neg.readFp2 s.mem (s.readReg64 .x0)).values
      (Crypto.BlsFp6Neg.readFp2 s.mem (s.readReg64 .x1)).values at answer
  rw [x2, x0, x1] at answer
  obtain ⟨ret, live, abi, frame⟩ := And.intro effect.ret
    (And.intro effect.live (And.intro effect.abi effect.outside))
  obtain ⟨events, replay⟩ := Crypto.BlsFp2MulStandard.ARM64.path_of_running
    (show s.pc = multiplyBase base from here.pc) (ctx.loaded .multiply) live
  have outside (p : Address) (childOutside : ¬(layout c.cpu).child.Contains p)
      (outOutside : ¬((Operand.work i).region (layout c.cpu)).Contains p) : out.mem.cells p = s.mem.cells p := by
    apply frame p
    · change ¬(⟨s.readReg64 .x2, 96⟩ : Region).Contains p
      rw [x2]
      exact outOutside
    · intro stackHit
      exact childOutside (child_frame_inside c here.pointers 384 (by decide) (by decide) p stackHit)
  have exactReplay : Replay (imageAt base .multiply) s Crypto.BlsFp2MulStandard.ARM64.code events out := replay
  have path : LinkedExecution (imageAt base) s events out :=
    @replay_linked Image (imageAt base) .multiply s out Crypto.BlsFp2MulStandard.ARM64.code events
      exactReplay Crypto.BlsFp2MulStandard.ARM64.allowedCode
  refine ⟨events, ⟨path, ⟨answer, ?_⟩, outside, ret, live, abi.stack,
    Crypto.BlsFp6Mul.ARM64.ModeledCPUABI.register_frame abi⟩, exactReplay⟩
  intro op other
  exact preserves_read (valid_layout c) other.symm outside

end Crypto.BlsFp12CyclotomicSquareStandard.ARM64
