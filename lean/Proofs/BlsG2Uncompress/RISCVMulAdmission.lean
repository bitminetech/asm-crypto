import Proofs.BlsG2Uncompress.RISCVMulCall
import Proofs.BlsG2Uncompress.RISCVParserFrame

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFp2MulStandard.RISCV64

/-- Static requirements on the caller layout, code, constants and access rights.
    The operand bounds are derived separately from the computed data. -/
structure MulPlacement (cpu : CPU) : Prop where
  placed : Placed cpu cpu
  grants : Permissions cpu cpu
  codeValid : ∀ r : Image, (extent cpu r).Valid
  constantValid : ∀ op : Crypto.BlsFp2MulStandard.Operation, (constants cpu op).Valid
  leftValid : (leftInput cpu).Valid
  rightValid : (rightInput cpu).Valid
  resultValid : (destination cpu).Valid
  stackValid : (stack cpu).Valid
  stackSepCode : ∀ r : Image, (stack cpu).Disjoint (extent cpu r)
  stackSepPool : ∀ op : Crypto.BlsFp2MulStandard.Operation, (stack cpu).Disjoint (constants cpu op)
  stackSepLeft : (stack cpu).Disjoint (leftInput cpu)
  stackSepRight : (stack cpu).Disjoint (rightInput cpu)
  stackSepResult : (stack cpu).Disjoint (destination cpu)
  resultSepCode : ∀ r : Image, (destination cpu).Disjoint (extent cpu r)
  resultSepPool : ∀ op : Crypto.BlsFp2MulStandard.Operation, (destination cpu).Disjoint (constants cpu op)
  outputLeft : (destination cpu).Disjoint (leftInput cpu)
  outputRight : (destination cpu).Disjoint (rightInput cpu)
  alignedStack : (cpu.reg 2).toNat % 16 = 0
  alignedReturn : (cpu.reg 1).toNat % 2 = 0
  alignedResult : (destination cpu).base.toNat % 8 = 0
  alignedLeft : (leftInput cpu).base.toNat % 8 = 0
  alignedRight : (rightInput cpu).base.toNat % 8 = 0
  modulusValue : ∀ op : Crypto.BlsFp2MulStandard.Operation, readLimbs cpu.mem (constants cpu op).base = modulusWords
  negInverseValue : cpu.mem.read64 ((constants cpu .multiply).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  frozen : ∀ op : Crypto.BlsFp2MulStandard.Operation, ∀ i < (constants cpu op).bytes,
    let p := cpu.mem.perm ((constants cpu op).base + BitVec.ofNat 64 i)
    (p.w && !p.x) = false

theorem MulPlacement.advance (h : MulPlacement s) (same : SamePublic t s)
    (stable : Stable s t) :
    MulPlacement t := by
  have addr (r : Image) : r.addr t = r.addr s := by cases r <;> simp only [Image.addr, same.pc]
  have ext (r : Image) : extent t r = extent s r := by rw [extent, extent, addr]
  have pool (op : Crypto.BlsFp2MulStandard.Operation) : constants t op = constants s op := by cases op <;> simp only [constants, same.pc]
  have sp : t.reg 2 = s.reg 2 := same.stack
  have res : t.reg 12 = s.reg 12 := same.result
  have leftSide : leftInput t = leftInput s := by simp only [leftInput, same.left]
  have rightSide : rightInput t = rightInput s := by simp only [rightInput, same.right]
  have dst : destination t = destination s := by simp only [destination, res]
  have stk : stack t = stack s := by simp only [stack, sp]
  refine {
    placed := ?_, grants := ?_
    codeValid := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.codeValid
    constantValid := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.constantValid
    leftValid := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.leftValid
    rightValid := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.rightValid
    resultValid := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.resultValid
    stackValid := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.stackValid
    stackSepCode := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.stackSepCode
    stackSepPool := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.stackSepPool
    stackSepLeft := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.stackSepLeft
    stackSepRight := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.stackSepRight
    stackSepResult := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.stackSepResult
    resultSepCode := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.resultSepCode
    resultSepPool := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.resultSepPool
    outputLeft := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.outputLeft
    outputRight := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.outputRight
    alignedStack := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.alignedStack
    alignedReturn := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.alignedReturn
    alignedResult := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.alignedResult
    alignedLeft := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.alignedLeft
    alignedRight := by simpa only [ext, pool, leftSide, rightSide, dst, stk, same.link, sp] using h.alignedRight
    frozen := fun op => by rw [pool, stable.permissions]; exact h.frozen op
    modulusValue := ?_, negInverseValue := ?_ }
  · constructor
    · intro r
      rw [addr]
      exact (stable.keeps_executable_image (bytes := r.bytes) (imageBase := r.addr s)
        (h.placed.image r) (h.placed.exec r)).1
    · intro r
      rw [addr]
      exact stable.keeps_exec _ _ (h.placed.exec r)
    · intro r
      rw [addr]
      exact h.placed.even r
  · have step := stable.keeps_access
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals simp only [pool, leftSide, rightSide, dst, stk]
    · exact fun off al ok => step _ (h.grants.left off al ok)
    · exact fun off al ok => step _ (h.grants.right off al ok)
    · exact fun op off al ok => step _ (h.grants.table op off al ok)
    · exact fun off al ok => step _ (h.grants.result off al ok)
    · exact fun off al ok => step _ (h.grants.stackRead off al ok)
    · exact fun off al ok => step _ (h.grants.stackWrite off al ok)
  · intro op
    rw [pool, ← h.modulusValue op]
    apply stable.readonly_limbs
    intro i hi
    exact h.frozen op i (by cases op <;> simp only [constants] <;> omega)
  · rw [pool, ← h.negInverseValue]
    apply stable.readonly_word
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h.frozen .multiply (48 + i.val) (by change 48 + i.val < 56; omega)

theorem MulPlacement.resources (h : MulPlacement s) (same : SamePublic t s)
    (stable : Stable s t) (pc : t.pc = base)
    (left : (readFp2 t.mem (t.reg 10#5)).canonical)
    (right : (readFp2 t.mem (t.reg 11#5)).canonical) :
    ∃ c : Resources base, c.cpu = t := by
  have a := h.advance same stable
  refine ⟨{
    cpu := t, pc := pc
    placed := a.placed
    grants := a.grants
    codeValid := a.codeValid
    constantValid := a.constantValid
    leftValid := a.leftValid
    rightValid := a.rightValid
    resultValid := a.resultValid
    stackValid := a.stackValid
    stackSepCode := a.stackSepCode
    stackSepPool := a.stackSepPool
    stackSepLeft := a.stackSepLeft
    stackSepRight := a.stackSepRight
    stackSepResult := a.stackSepResult
    resultSepCode := a.resultSepCode
    resultSepPool := a.resultSepPool
    outputLeft := a.outputLeft
    outputRight := a.outputRight
    alignedStack := a.alignedStack
    alignedReturn := a.alignedReturn
    alignedResult := a.alignedResult
    alignedLeft := a.alignedLeft
    alignedRight := a.alignedRight
    modulusValue := a.modulusValue
    negInverseValue := a.negInverseValue
    leftCanonical := left, rightCanonical := right }, rfl⟩

#print axioms MulPlacement.advance
#print axioms MulPlacement.resources

end Crypto.BlsG2Uncompress.RISCV64
