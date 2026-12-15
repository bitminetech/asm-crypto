import Proofs.BlsG2Add.RISCVShortBounds
import Proofs.BlsFp2MulStandard.RISCVClipped

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG2Add.RISCV64.Mul

open Crypto.BlsG2Double (Callee residue pointRegion Pair bytes_value)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Mul (reduced product_reference)
open Crypto.BlsFp6Mul.RISCV64 (view restricted_read64 view_mem)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp2Mul (coeffs)
open Crypto.BlsFp2MulStandard.RISCV64
  (Resources constants extent parameters destination stack leftInput rightInput clipped trace
    inputCoefficients complete full_execution restore_path)

private theorem pool_link {start s : CPU} (pc : s.pc = (BlsG2Double.RISCV64.anchor (doubleAnchor start) .mul).pc)
    (op : BlsFp2MulStandard.Operation) : BlsFp2MulStandard.RISCV64.constants s op = arithmeticPool start (id op) := by
  cases op <;> simp only [BlsFp2MulStandard.RISCV64.constants, arithmeticPool, BlsG2Double.RISCV64.arithmeticPool, pc, id, BlsG2Double.RISCV64.anchor,
    BlsG2Double.RISCV64.Callee.delta, BlsFp2MulStandard.RISCV64.constants]


private theorem canonical_coefficients (s : CPU) (p : Addr) (h : reduced (readFp2 s.mem p).values) :
    (inputCoefficients s.mem p).canonical := by
  exact ⟨by simpa only [inputCoefficients, BlsFp2Add.Coefficients.bytes, ofLE_words] using h.1,
    by simpa only [inputCoefficients, BlsFp2Add.Coefficients.bytes, ofLE_words] using h.2⟩

def resources {base : Addr} (c : Invocation base) {s : CPU} (placed : Placed c.cpu s)
    (ctx : Context c.cpu s) (i : Fin 11) (a b : Operand) (distinct : a ≠ b) (go : Located c.cpu s ⟨.mul, i, a, b⟩)
    (fresh : (⟨.mul, i, a, b⟩ : Stage).fresh)
    (aCan : reduced (operandValue (layout c.cpu) s.mem a)) (bCan : reduced (operandValue (layout c.cpu) s.mem b)) :
    BlsFp2MulStandard.RISCV64.Resources (BlsG2Double.RISCV64.anchor (doubleAnchor c.cpu) .mul).pc := by
  have pc : s.pc = (BlsG2Double.RISCV64.anchor (doubleAnchor c.cpu) .mul).pc := by simpa [Stage.callee, distinct] using go.pc
  have aReg : s.reg 10#5 = (operandRegion (layout c.cpu) a).base := go.first
  have dReg : s.reg 12#5 = (workSlot (layout c.cpu) i).base := by
    simpa only [Stage.callee, if_neg distinct, if_neg (by decide : Callee.mul ≠ .square)] using go.output
  have left : leftInput s = operandRegion (layout c.cpu) a := by
    change fp2Region (s.reg 10#5) = _; rw [aReg]; exact operand_pair _ _
  have bReg : s.reg 11#5 = (operandRegion (layout c.cpu) b).base := go.second (by simp [Stage.callee, distinct])
  have right : rightInput s = operandRegion (layout c.cpu) b := by
    change fp2Region (s.reg 11#5) = _; rw [bReg]; exact operand_pair _ _
  have dst : destination s = workSlot (layout c.cpu) i := by change (⟨s.reg 12#5, 96⟩ : Region) = _; rw [dReg]; rfl
  have frame : BlsFp2MulStandard.RISCV64.stack s = shortFrame c.cpu 304 := short_frame go.stack 304 (by decide)
  have pool := pool_link pc
  have img (j : BlsFp2MulStandard.RISCV64.Image) : j.addr s = (Image.child (.multiply j)).addr c.cpu := by
    cases j <;> simp only [Image.addr, BlsG2Double.RISCV64.Image.addr, BlsFp2MulStandard.RISCV64.Image.addr, pc]
  have code (j : BlsFp2MulStandard.RISCV64.Image) : BlsFp2MulStandard.RISCV64.extent s j = RISCV64.extent c.cpu (Image.child (.multiply j)) := by
    unfold BlsFp2MulStandard.RISCV64.extent RISCV64.extent Image.bytes BlsG2Double.RISCV64.Image.bytes
    rw [img]
  have frameSpill (p : Addr) (h : (BlsFp2MulStandard.RISCV64.stack s).Contains p) : (layout c.cpu).spill.Contains p :=
    short_inside c 304 (by decide) (by decide) p (frame ▸ h)
  have frameStack (p : Addr) (h : (BlsFp2MulStandard.RISCV64.stack s).Contains p) : (stackRegion c.cpu).Contains p :=
    spill_inside c p (frameSpill p h)
  have destStack (p : Addr) (h : (destination s).Contains p) : (stackRegion c.cpu).Contains p :=
    work_inside c p (workSlot_inside (layout_valid c) i p (dst ▸ h))
  exact {
    cpu := s
    pc := pc
    placed := ⟨fun id => img id ▸ placed.image (Image.child (.multiply id)),
      fun id => img id ▸ placed.exec (Image.child (.multiply id)),
      fun id => img id ▸ placed.even (Image.child (.multiply id))⟩
    grants := {
      left := left.symm ▸ operand_read c ctx a
      right := right.symm ▸ operand_read c ctx b
      table := fun op => (pool op).symm ▸ (fun o h k => ctx.grants _ (c.readArithmetic (id op) o h k))
      result := dst.symm ▸ operand_write c ctx i
      stackRead := frame.symm ▸ short_read c ctx 304 (by decide) (by decide)
      stackWrite := frame.symm ▸ short_write c ctx 304 (by decide) (by decide)
    }
    codeValid := fun id => (code id).symm ▸ c.codeValid (Image.child (.multiply id))
    constantValid := fun op => (pool op).symm ▸ c.arithmeticValid (id op)
    leftValid := left.symm ▸ operand_valid c a
    resultValid := dst.symm ▸ workSlot_valid (layout_valid c) i
    stackValid := frame.symm ▸ short_valid c 304 (by decide) (by decide)
    stackSepCode := fun id p h => c.stackCode (Image.child (.multiply id)) p ⟨frameStack p h.1, code id ▸ h.2⟩
    stackSepPool := fun op p h => c.stackArithmetic (id op) p ⟨frameStack p h.1, pool op ▸ h.2⟩
    stackSepLeft := fun p h => child_operand c a p ⟨frameSpill p h.1, left ▸ h.2⟩
    stackSepResult := fun p h => child_operand c (.temporary i) p
      ⟨frameSpill p h.1, show (workSlot (layout c.cpu) i).Contains p from dst ▸ h.2⟩
    resultSepCode := fun id p h => c.stackCode (Image.child (.multiply id)) p ⟨destStack p h.1, code id ▸ h.2⟩
    resultSepPool := fun op p h => c.stackArithmetic (id op) p ⟨destStack p h.1, pool op ▸ h.2⟩
    outputLeft := by rw [dst, left]; exact operand_disjoint c i a fresh.1
    rightValid := right.symm ▸ operand_valid c b
    stackSepRight := fun p h => child_operand c b p ⟨frameSpill p h.1, right ▸ h.2⟩
    outputRight := by rw [dst, right]; exact operand_disjoint c i b fresh.2
    alignedRight := right.symm ▸ operand_aligned c b
    rightCanonical := by rw [right]; exact canonical_coefficients s _ bCan
    leftCanonical := by rw [left]; exact canonical_coefficients s _ aCan
    alignedStack := go.stack.symm ▸ work_aligned c
    alignedReturn := go.link
    alignedResult := dst.symm ▸ operand_aligned c (.temporary i)
    alignedLeft := left.symm ▸ operand_aligned c a
    modulusValue := fun op => (congrArg Region.base (pool op)).symm ▸ ctx.arithmetic (id op)
    negInverseValue := (congrArg Region.base (pool .multiply)).symm ▸ ctx.inverse
  }

theorem execute {base : Addr} (c : Invocation base) {s : CPU} (placed : Placed c.cpu s)
    (ctx : Context c.cpu s) (i : Fin 11) (a b : Operand) (distinct : a ≠ b) (go : Located c.cpu s ⟨.mul, i, a, b⟩)
    (fresh : (⟨.mul, i, a, b⟩ : Stage).fresh)
    (aCan : reduced (operandValue (layout c.cpu) s.mem a)) (bCan : reduced (operandValue (layout c.cpu) s.mem b)) :
    ∃ out,
      Path c.cpu s (trace (view (BlsFp2MulStandard.RISCV64.parameters s) s)) out ∧
      StageEffect (layout c.cpu) ⟨.mul, i, a, b⟩ s.mem out.mem ∧
      out.pc = s.reg 1 ∧ out.reg 2 = (layout c.cpu).work ∧
      (∀ j : Fin 13, out.reg (frameSlot j.val).register = s.reg (frameSlot j.val).register) ∧
      (out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4) := by
  let source := resources c placed ctx i a b distinct go fresh aCan bCan
  let child := clipped source
  obtain ⟨path, native⟩ := full_execution child
  have cpu : child.cpu = view (BlsFp2MulStandard.RISCV64.parameters s) s := rfl
  obtain ⟨out, actualPath, final, unchanged⟩ := BlsFp2MulStandard.RISCV64.restore_path path cpu
  rw [final] at native
  have pc : child.cpu.pc = (BlsG2Double.RISCV64.anchor (doubleAnchor c.cpu) .mul).pc := source.pc
  refine ⟨out, lift_child (BlsG2Double.RISCV64.lift_multiply pc actualPath), ⟨?_, ?_⟩, native.returns,
    native.stack.trans go.stack, native.saved, native.platform⟩
  · have value := native.value
    have result : s.reg 12#5 = (workSlot (layout c.cpu) i).base := by
      simpa only [Stage.callee, if_neg distinct, if_neg (by decide : Callee.mul ≠ .square)] using go.output
    have leftReg : s.reg 10#5 = (operandRegion (layout c.cpu) a).base := go.first
    change (coeffs (view (BlsFp2MulStandard.RISCV64.parameters s) out).mem (s.reg 12#5)).values =
      BlsFp2MulStandard.ethlibReference (coeffs (view (BlsFp2MulStandard.RISCV64.parameters s) s).mem (s.reg 10#5)).bytes (coeffs (view (BlsFp2MulStandard.RISCV64.parameters s) s).mem (s.reg 11#5)).bytes at value
    simp only [view_mem, coeffs, readWords, restricted_read64] at value
    have rightReg : s.reg 11#5 = (operandRegion (layout c.cpu) b).base := go.second (by simp [Stage.callee, distinct])
    rw [result, leftReg, rightReg,
      BlsFp2MulStandard.ethlib_agreement _ _ (by rw [BlsFp2Add.Coefficients.bytes, ofLE_words]; exact aCan.1)
        (by rw [BlsFp2Add.Coefficients.bytes, ofLE_words]; exact aCan.2)
        (by rw [BlsFp2Add.Coefficients.bytes, ofLE_words]; exact bCan.1)
        (by rw [BlsFp2Add.Coefficients.bytes, ofLE_words]; exact bCan.2)] at value
    rw [← product_reference] at value
    change temporaryValue (layout c.cpu) out.mem i = BlsFp6Mul.product (BlsG2Double.representative (readFp2 s.mem (operandRegion (layout c.cpu) a).base).bytes) (BlsG2Double.representative (readFp2 s.mem (operandRegion (layout c.cpu) b).base).bytes) at value
    rw [bytes_value, bytes_value] at value
    exact value
  · intro p spill work
    apply unchanged p
    intro positive
    rcases positive with dest | frame
    · apply work
      have result : s.reg 12#5 = (workSlot (layout c.cpu) i).base := by
        simpa only [Stage.callee, if_neg distinct, if_neg (by decide : Callee.mul ≠ .square)] using go.output
      change (⟨s.reg 12#5, 96⟩ : Region).Contains p at dest
      rw [result] at dest
      exact dest
    · exact spill (short_inside c 304 (by decide) (by decide) p
        ((show BlsFp2MulStandard.RISCV64.stack s = shortFrame c.cpu 304 from short_frame go.stack 304 (by decide)) ▸ frame))

end Crypto.BlsG2Add.RISCV64.Mul
