import Proofs.BlsMiller.RISCVCall
import Proofs.BlsFp2SquareStandard.RISCVClipped

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5900000
namespace Crypto.BlsMiller.RISCV64.Square

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.RISCV64 (view restricted_read64 view_mem)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (coeffs)
open Crypto.BlsFp2SquareStandard.RISCV64
  (destination input clipped trace inputCoefficients full_execution)

variable {k : Bool} {start s : CPU} {l : Layout} {own : Nat} {a b d : Slot}

private theorem canonical_coefficients (s : CPU) (p : Addr) (h : reduced (readFp2 s.mem p).values) :
    (inputCoefficients s.mem p).canonical := by
  exact ⟨by simpa only [inputCoefficients, BlsFp2Add.Coefficients.bytes, ofLE_words] using h.1,
    by simpa only [inputCoefficients, BlsFp2Add.Coefficients.bytes, ofLE_words] using h.2⟩

def resources (c : Call k start l own s ⟨.square,a,b,d⟩) :
    BlsFp2SquareStandard.RISCV64.Resources (anchor k start .square).pc := by
  have pc : s.pc = (anchor k start .square).pc := c.pc
  have aReg : s.reg 10 = (l.slot a).base := c.first
  have dReg : s.reg 11 = (l.slot d).base := c.output
  have left : input s = l.slot a := by
    change (⟨s.reg 10,96⟩ : Region) = _
    rw [aReg]
    rfl
  have dst : destination s = l.slot d := by
    change (⟨s.reg 11,96⟩ : Region) = _
    rw [dReg]
    rfl
  have frame : BlsFp2SquareStandard.RISCV64.stack s = below l 384 0 := c.frame 384
  have fits := c.fits (by decide : 384 ≤ 384)
  have pos : 0 < 384 := by decide
  have rights := c.frameRights (by decide : 384 ≤ 384) pos (by decide)
  have sp := c.ctx.bounds.space
  have pool := square_table pc
  have code (j : BlsFp2SquareStandard.RISCV64.Image) :
      BlsFp2SquareStandard.RISCV64.extent s j = RISCV64.extent start (.square j : Image k) := by
    unfold BlsFp2SquareStandard.RISCV64.extent RISCV64.extent Image.bytes
    rw [square_addr pc]
  exact {
    cpu := s
    pc := pc
    placed := c.ctx.placed.square pc
    grants := {
      source := left.symm ▸ c.left
      table := fun op => (pool op).symm ▸ c.ctx.readArithmetic (squareOperation op)
      result := dst.symm ▸ c.result
      stackRead := frame.symm ▸ rights.1
      stackWrite := frame.symm ▸ rights.2
    }
    codeValid := fun i => (code i).symm ▸ c.ctx.bounds.codeValid (.square i)
    constantValid := fun op => (pool op).symm ▸ c.ctx.bounds.arithmeticValid (squareOperation op)
    inputValid := left.symm ▸ Layout.slot_valid sp.valid c.ports.left
    resultValid := dst.symm ▸ Layout.slot_valid sp.valid c.ports.output
    stackValid := frame.symm ▸ sp.below_valid fits pos
    stackSepCode := by
      intro i
      rw [frame,code]
      exact sp.below_fixed fits pos (c.ctx.bounds.codeFixed _)
    stackSepPool := by
      intro i
      rw [frame,pool]
      exact sp.below_fixed fits pos (c.ctx.bounds.arithmeticFixed _)
    stackSepInput := by rw [frame,left]; exact sp.below_slot fits pos c.ports.left
    stackSepResult := by rw [frame,dst]; exact sp.below_slot fits pos c.ports.output
    resultSepCode := by
      intro i
      rw [dst,code]
      exact c.outSep (c.ctx.bounds.codeFixed _)
    resultSepPool := by
      intro i
      rw [dst,pool]
      exact c.outSep (c.ctx.bounds.arithmeticFixed _)
    inputAlias := by rw [dst,left]; exact c.ports.leftSep
    inputCanonical := by rw [left]; exact canonical_coefficients s _ c.operands.left
    alignedStack := c.stack.symm ▸ c.ctx.bounds.aligned.work
    alignedReturn := c.link
    alignedResult := dst.symm ▸ c.ctx.bounds.aligned.slot d
    alignedInput := left.symm ▸ c.ctx.bounds.aligned.slot a
    modulusValue := fun op => (congrArg Region.base (pool op)).symm ▸ c.ctx.arithmetic (squareOperation op)
    negInverseValue := (congrArg Region.base (pool .multiply)).symm ▸ c.ctx.inverse
  }

noncomputable def events (s : CPU) := trace (view (BlsFp2SquareStandard.RISCV64.parameters s) s)

theorem execute (c : Call k start l own s ⟨.square,a,b,d⟩) :
    Returns k start l s ⟨.square,a,b,d⟩ (events s) := by
  let child := clipped (resources c)
  obtain ⟨path, native⟩ := full_execution child
  have cpu : child.cpu = view (BlsFp2SquareStandard.RISCV64.parameters s) s := rfl
  obtain ⟨out, actualPath, final, unchanged⟩ := BlsFp2SquareStandard.RISCV64.restore_path path cpu
  rw [final] at native
  have pc : child.cpu.pc = (anchor k start .square).pc := c.pc
  refine ⟨out, lift_square pc actualPath, c.ports.effect ?_ ?_, native.returns,
    native.stack.trans c.stack, native.saved, native.platform⟩
  · have value := native.value
    have result : s.reg 11#5 = (l.slot d).base := c.output
    have leftReg : s.reg 10#5 = (l.slot a).base := c.first
    change (coeffs (view (BlsFp2SquareStandard.RISCV64.parameters s) out).mem (s.reg 11#5)).values =
      BlsFp2SquareStandard.ethlibReference (coeffs (view (BlsFp2SquareStandard.RISCV64.parameters s) s).mem (s.reg 10#5)).bytes at value
    simp only [view_mem, coeffs, readWords, restricted_read64] at value
    rw [result, leftReg, BlsFp2SquareStandard.ethlib_agreement _ (by rw [BlsFp2Add.Coefficients.bytes, ofLE_words]; exact c.operands.left.1)
        (by rw [BlsFp2Add.Coefficients.bytes, ofLE_words]; exact c.operands.left.2)] at value
    exact value
  · intro p spill dest
    apply unchanged p
    rintro (written | stack)
    · have result : s.reg 11 = (l.slot d).base := c.output
      change (⟨s.reg 11,96⟩ : Region).Contains p at written
      rw [result] at written
      exact dest written
    · have frame : BlsFp2SquareStandard.RISCV64.stack s = below l 384 0 := c.frame 384
      exact spill (c.ctx.bounds.space.below_spill (c.fits (by decide : 384 ≤ 384)) (by decide)
        p (frame ▸ stack))

#print axioms resources

#print axioms execute

end Crypto.BlsMiller.RISCV64.Square
