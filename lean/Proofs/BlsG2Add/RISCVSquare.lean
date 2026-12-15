import Proofs.BlsG2Add.RISCVShortBounds
import Proofs.BlsFp2SquareStandard.RISCVClipped

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG2Add.RISCV64.Square

open Crypto.BlsG2Double (Callee residue pointRegion Pair bytes_value square_reference)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Mul (reduced product_reference)
open Crypto.BlsFp6Mul.RISCV64 (view restricted_read64 view_mem)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFp2Mul (coeffs)
open Crypto.BlsFp2SquareStandard.RISCV64
  (Resources constants extent parameters destination stack input clipped trace
    inputCoefficients complete full_execution restore_path)

private def squareOperation : BlsFp2SquareStandard.Operation → BlsFp2MulStandard.Operation
  | .add => .add
  | .subtract => .subtract
  | .multiply => .multiply

private theorem pool_link {start s : CPU} (pc : s.pc = (BlsG2Double.RISCV64.anchor (doubleAnchor start) .square).pc)
    (op : BlsFp2SquareStandard.Operation) : BlsFp2SquareStandard.RISCV64.constants s op = arithmeticPool start (squareOperation op) := by
  unfold BlsFp2SquareStandard.RISCV64.constants
  cases op <;> rw [pc]
  · change (⟨(doubleAnchor start).pc + (-992#64) + 38272#64 + BitVec.ofNat 64 BlsFpAdd.StandardImage.riscvModulusOffset, 48⟩ : Region) =
      ⟨(doubleAnchor start).pc + (-1184#64) + 38464#64 + BitVec.ofNat 64 BlsFpAdd.StandardImage.riscvModulusOffset, 48⟩
    simp only [BitVec.add_assoc]
    rfl
  · change (⟨(doubleAnchor start).pc + (-992#64) + 38816#64 + BitVec.ofNat 64 BlsFpSub.StandardImage.riscvModulusOffset, 48⟩ : Region) =
      ⟨(doubleAnchor start).pc + (-1184#64) + 39008#64 + BitVec.ofNat 64 BlsFpSub.StandardImage.riscvModulusOffset, 48⟩
    simp only [BitVec.add_assoc]
    rfl
  · change (⟨(doubleAnchor start).pc + (-992#64) + 39216#64 + BitVec.ofNat 64 BlsFpMul.Standard.riscvModulusOffset, 56⟩ : Region) =
      ⟨(doubleAnchor start).pc + (-1184#64) + 39408#64 + BitVec.ofNat 64 BlsFpMul.Standard.riscvModulusOffset, 56⟩
    simp only [BitVec.add_assoc]
    rfl

private theorem canonical_coefficients (s : CPU) (p : Addr) (h : reduced (readFp2 s.mem p).values) :
    (inputCoefficients s.mem p).canonical := by
  exact ⟨by simpa only [inputCoefficients, BlsFp2Add.Coefficients.bytes, ofLE_words] using h.1,
    by simpa only [inputCoefficients, BlsFp2Add.Coefficients.bytes, ofLE_words] using h.2⟩

def resources {base : Addr} (c : Invocation base) {s : CPU} (placed : Placed c.cpu s)
    (ctx : Context c.cpu s) (i : Fin 11) (a : Operand) (go : Located c.cpu s ⟨.mul, i, a, a⟩)
    (fresh : (⟨.mul, i, a, a⟩ : Stage).fresh)
    (aCan : reduced (operandValue (layout c.cpu) s.mem a)) :
    BlsFp2SquareStandard.RISCV64.Resources (BlsG2Double.RISCV64.anchor (doubleAnchor c.cpu) .square).pc := by
  have pc : s.pc = (BlsG2Double.RISCV64.anchor (doubleAnchor c.cpu) .square).pc := by simpa [Stage.callee, if_pos rfl] using go.pc
  have aReg : s.reg 10#5 = (operandRegion (layout c.cpu) a).base := go.first
  have dReg : s.reg 11#5 = (workSlot (layout c.cpu) i).base := by
    simpa only [Stage.callee, if_pos rfl] using go.output
  have left : input s = operandRegion (layout c.cpu) a := by
    change fp2Region (s.reg 10#5) = _; rw [aReg]; exact operand_pair _ _
  have dst : destination s = workSlot (layout c.cpu) i := by change (⟨s.reg 11#5, 96⟩ : Region) = _; rw [dReg]; rfl
  have frame : BlsFp2SquareStandard.RISCV64.stack s = shortFrame c.cpu 384 := short_frame go.stack 384 (by decide)
  have pool := pool_link pc
  have img (j : BlsFp2SquareStandard.RISCV64.Image) : j.addr s = (Image.child (.square j)).addr c.cpu := by
    cases j <;> simp only [Image.addr, BlsG2Double.RISCV64.Image.addr, BlsFp2SquareStandard.RISCV64.Image.addr, pc]
  have code (j : BlsFp2SquareStandard.RISCV64.Image) : BlsFp2SquareStandard.RISCV64.extent s j = RISCV64.extent c.cpu (Image.child (.square j)) := by
    unfold BlsFp2SquareStandard.RISCV64.extent RISCV64.extent Image.bytes BlsG2Double.RISCV64.Image.bytes
    rw [img]
  have frameSpill (p : Addr) (h : (BlsFp2SquareStandard.RISCV64.stack s).Contains p) : (layout c.cpu).spill.Contains p :=
    short_inside c 384 (by decide) (by decide) p (frame ▸ h)
  have frameStack (p : Addr) (h : (BlsFp2SquareStandard.RISCV64.stack s).Contains p) : (stackRegion c.cpu).Contains p :=
    spill_inside c p (frameSpill p h)
  have destStack (p : Addr) (h : (destination s).Contains p) : (stackRegion c.cpu).Contains p :=
    work_inside c p (workSlot_inside (layout_valid c) i p (dst ▸ h))
  exact {
    cpu := s
    pc := pc
    placed := ⟨fun id => img id ▸ placed.image (Image.child (.square id)),
      fun id => img id ▸ placed.exec (Image.child (.square id)),
      fun id => img id ▸ placed.even (Image.child (.square id))⟩
    grants := {
      source := left.symm ▸ operand_read c ctx a
      table := fun op => (pool op).symm ▸ (fun o h k => ctx.grants _ (c.readArithmetic (squareOperation op) o h k))
      result := dst.symm ▸ operand_write c ctx i
      stackRead := frame.symm ▸ short_read c ctx 384 (by decide) (by decide)
      stackWrite := frame.symm ▸ short_write c ctx 384 (by decide) (by decide)
    }
    codeValid := fun id => (code id).symm ▸ c.codeValid (Image.child (.square id))
    constantValid := fun op => (pool op).symm ▸ c.arithmeticValid (squareOperation op)
    inputValid := left.symm ▸ operand_valid c a
    resultValid := dst.symm ▸ workSlot_valid (layout_valid c) i
    stackValid := frame.symm ▸ short_valid c 384 (by decide) (by decide)
    stackSepCode := fun id p h => c.stackCode (Image.child (.square id)) p ⟨frameStack p h.1, code id ▸ h.2⟩
    stackSepPool := fun op p h => c.stackArithmetic (squareOperation op) p ⟨frameStack p h.1, pool op ▸ h.2⟩
    stackSepInput := fun p h => child_operand c a p ⟨frameSpill p h.1, left ▸ h.2⟩
    stackSepResult := fun p h => child_operand c (.temporary i) p
      ⟨frameSpill p h.1, show (workSlot (layout c.cpu) i).Contains p from dst ▸ h.2⟩
    resultSepCode := fun id p h => c.stackCode (Image.child (.square id)) p ⟨destStack p h.1, code id ▸ h.2⟩
    resultSepPool := fun op p h => c.stackArithmetic (squareOperation op) p ⟨destStack p h.1, pool op ▸ h.2⟩
    inputAlias := by rw [dst, left]; exact operand_disjoint c i a fresh.1
    inputCanonical := by rw [left]; exact canonical_coefficients s _ aCan
    alignedStack := go.stack.symm ▸ work_aligned c
    alignedReturn := go.link
    alignedResult := dst.symm ▸ operand_aligned c (.temporary i)
    alignedInput := left.symm ▸ operand_aligned c a
    modulusValue := fun op => (congrArg Region.base (pool op)).symm ▸ ctx.arithmetic (squareOperation op)
    negInverseValue := (congrArg Region.base (pool .multiply)).symm ▸ ctx.inverse
  }

theorem execute {base : Addr} (c : Invocation base) {s : CPU} (placed : Placed c.cpu s)
    (ctx : Context c.cpu s) (i : Fin 11) (a : Operand) (go : Located c.cpu s ⟨.mul, i, a, a⟩)
    (fresh : (⟨.mul, i, a, a⟩ : Stage).fresh)
    (aCan : reduced (operandValue (layout c.cpu) s.mem a)) :
    ∃ out,
      Path c.cpu s (trace (view (BlsFp2SquareStandard.RISCV64.parameters s) s)) out ∧
      StageEffect (layout c.cpu) ⟨.mul, i, a, a⟩ s.mem out.mem ∧
      out.pc = s.reg 1 ∧ out.reg 2 = (layout c.cpu).work ∧
      (∀ j : Fin 13, out.reg (frameSlot j.val).register = s.reg (frameSlot j.val).register) ∧
      (out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4) := by
  let source := resources c placed ctx i a go fresh aCan
  let child := clipped source
  obtain ⟨path, native⟩ := full_execution child
  have cpu : child.cpu = view (BlsFp2SquareStandard.RISCV64.parameters s) s := rfl
  obtain ⟨out, actualPath, final, unchanged⟩ := BlsFp2SquareStandard.RISCV64.restore_path path cpu
  rw [final] at native
  have pc : child.cpu.pc = (BlsG2Double.RISCV64.anchor (doubleAnchor c.cpu) .square).pc := source.pc
  refine ⟨out, lift_child (BlsG2Double.RISCV64.lift_square pc actualPath), ⟨?_, ?_⟩, native.returns,
    native.stack.trans go.stack, native.saved, native.platform⟩
  · have value := native.value
    have result : s.reg 11#5 = (workSlot (layout c.cpu) i).base := by
      simpa only [Stage.callee, if_pos rfl] using go.output
    have leftReg : s.reg 10#5 = (operandRegion (layout c.cpu) a).base := go.first
    change (coeffs (view (BlsFp2SquareStandard.RISCV64.parameters s) out).mem (s.reg 11#5)).values =
      BlsFp2SquareStandard.ethlibReference (coeffs (view (BlsFp2SquareStandard.RISCV64.parameters s) s).mem (s.reg 10#5)).bytes at value
    simp only [view_mem, coeffs, readWords, restricted_read64] at value
    rw [result, leftReg, BlsFp2SquareStandard.ethlib_agreement _ (by rw [BlsFp2Add.Coefficients.bytes, ofLE_words]; exact aCan.1)
        (by rw [BlsFp2Add.Coefficients.bytes, ofLE_words]; exact aCan.2)] at value
    rw [← square_reference] at value
    change temporaryValue (layout c.cpu) out.mem i = residue .mul (BlsG2Double.representative (readFp2 s.mem (operandRegion (layout c.cpu) a).base).bytes) (BlsG2Double.representative (readFp2 s.mem (operandRegion (layout c.cpu) a).base).bytes) at value
    rw [bytes_value] at value
    exact value
  · intro p spill work
    apply unchanged p
    intro positive
    rcases positive with dest | frame
    · apply work
      have result : s.reg 11#5 = (workSlot (layout c.cpu) i).base := by
        simpa only [Stage.callee, if_pos rfl] using go.output
      change (⟨s.reg 11#5, 96⟩ : Region).Contains p at dest
      rw [result] at dest
      exact dest
    · exact spill (short_inside c 384 (by decide) (by decide) p
        ((show BlsFp2SquareStandard.RISCV64.stack s = shortFrame c.cpu 384 from short_frame go.stack 384 (by decide)) ▸ frame))

end Crypto.BlsG2Add.RISCV64.Square
