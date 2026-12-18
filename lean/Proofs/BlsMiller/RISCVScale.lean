import Proofs.BlsMiller.RISCVCall
import Proofs.BlsG2Double.RISCVShortBounds
import Proofs.BlsFp2MulFpStandard.RISCVResult
import Proofs.BlsFp2MulFpStandard.RISCVTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6900000
namespace Crypto.BlsMiller.RISCV64.Scale

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsG2Double.RISCV64 (read_bytes)
open Crypto.BlsFp2MulFpStandard.RISCV64
  (Resources ImageId childBase codeRegion left right destination lane
    trace native native_path serial_result saved)

variable {k : Bool} {start s : CPU} {l : Layout} {own : Nat} {a b d : Slot} {y : Bool}

def resources (c : Call k start l own s ⟨(if y then .scaleY else .scaleX),a,b,d⟩) :
    BlsFp2MulFpStandard.RISCV64.Resources (anchor k start .scaleX).pc := by
  have pc : s.pc = (anchor k start .scaleX).pc := by
    cases y
    · exact c.pc
    · rw [← scale_anchor]; exact c.pc
  have aReg : s.reg 10 = (l.slot a).base := c.first
  have bReg : s.reg 11 = (scalarSlot l y).base := by
    cases y
    · change s.reg 11 = l.p + 0#64
      rw [BitVec.add_zero]
      exact c.secondArg
    · exact c.secondArg
  have dReg : s.reg 12 = (l.slot d).base := by cases y <;> exact c.output
  have lhs : left s = l.slot a := by
    change (⟨s.reg 10,96⟩ : Region) = _
    rw [aReg]
    rfl
  have rgt : right s = scalarSlot l y := by
    change (⟨s.reg 11,48⟩ : Region) = _
    rw [bReg]
    rfl
  have dst : destination s = l.slot d := by
    change (⟨s.reg 12,96⟩ : Region) = _
    rw [dReg]
    rfl
  have frame : BlsFp2MulFpStandard.RISCV64.totalStack s = below l 112 0 := c.frame 112
  have fits := c.fits (by decide : 112 ≤ 384)
  have pos : 0 < 112 := by decide
  have rights := c.ctx.memory.below fits pos
  have sp := c.ctx.bounds.space
  have pool := scaleX_table pc
  have code (j : ImageId) :
      codeRegion s j = RISCV64.extent start (.scale j : Image k) := by
    unfold codeRegion RISCV64.extent Image.bytes
    rw [scale_addr pc]
  have valid := c.ctx.bounds.arithmeticValid .multiply
  have grant := c.ctx.readArithmetic .multiply
  refine {
    cpu := s
    pc := pc
    placed := c.ctx.placed.scale pc
    codeExtent := fun i => (code i).symm ▸ c.ctx.bounds.codeValid (.scale i)
    alignedSP := c.stack.symm ▸ c.ctx.bounds.aligned.work
    stackNoWrap := c.stack.symm ▸ sp.room fits
    linkAligned := c.link
    alignedLeft := lhs.symm ▸ c.ctx.bounds.aligned.slot a
    alignedRight := rgt.symm ▸ c.ctx.bounds.aligned.component y
    alignedOut := dst.symm ▸ c.ctx.bounds.aligned.slot d
    alignedTable := ?_
    leftReadable := lhs.symm ▸ ⟨Layout.slot_valid sp.valid c.ports.left,
      c.ctx.memory.read_slot c.ports.left c.leftRead⟩
    rightReadable := rgt.symm ▸ ⟨scalar_fits sp.valid y,c.ctx.memory.read_scalar y⟩
    tableReadable := pool.symm ▸ ⟨valid,read_bytes valid (by change 56 % 8 = 0; decide) grant⟩
    stackReadable := frame.symm ▸ ⟨sp.below_valid fits pos,rights.1⟩
    outExtent := dst.symm ▸ Layout.slot_valid sp.valid c.ports.output
    writeStack := frame.symm ▸ rights.2
    writeOut := dst.symm ▸ c.ctx.memory.write_slot c.ports.output c.ports.writable
    outSepLeft := by rw [dst,lhs]; exact c.ports.leftSep
    outSepRight := by rw [dst,rgt]; exact c.ports.scalarSep y
    outSepCode := by
      intro i
      rw [dst,code]
      exact c.outSep (c.ctx.bounds.codeFixed _)
    outSepTable := by rw [dst,pool]; exact c.outSep (c.ctx.bounds.arithmeticFixed _)
    stackSepLeft := by rw [frame,lhs]; exact sp.below_slot fits pos c.ports.left
    stackSepRight := by rw [frame,rgt]; exact sp.below_scalar fits pos y
    stackSepCode := by
      intro i
      rw [frame,code]
      exact sp.below_fixed fits pos (c.ctx.bounds.codeFixed _)
    stackSepTable := by rw [frame,pool]; exact sp.below_fixed fits pos (c.ctx.bounds.arithmeticFixed _)
    stackSepOut := by rw [frame,dst]; exact sp.below_slot fits pos c.ports.output
    poolMatches := by rw [pool]; exact c.ctx.arithmetic .multiply
    inverseMatches := by rw [pool]; exact c.ctx.inverse
    leftCanonical := ?_
    rightCanonical := ?_
  }
  · rw [pool]
    have align := grant 0 (by decide) (by change 8 ≤ 56; decide)
    simp only [Access.permitted, Crypto.RISCV64.Width.bytes,
     BitVec.add_zero, Bool.and_eq_true, beq_iff_eq] at align
    exact align.1
  · intro upper
    rw [lhs]
    cases upper
    · change (readWords s.mem ((l.slot a).base + 0#64)).value < _
      rw [BitVec.add_zero]
      exact c.operands.left.1
    · exact c.operands.left.2
  · rw [rgt]
    cases y
    · change (readWords s.mem (l.p + 0#64)).value < _
      rw [BitVec.add_zero]
      exact c.operands.scalar.1
    · exact c.operands.scalar.2

attribute [local irreducible] native

theorem execute (c : Call k start l own s ⟨(if y then .scaleY else .scaleX),a,b,d⟩) :
    Returns k start l s ⟨(if y then .scaleY else .scaleX),a,b,d⟩ (trace s) := by
  let child := resources c
  have cpu : child.cpu = s := rfl
  have path := native_path child
  have serial := serial_result child
  rw [cpu] at path serial
  have preserved := serial.registers
  have pc : s.pc = (anchor k start .scaleX).pc := by
    cases y
    · exact c.pc
    · rw [← scale_anchor]; exact c.pc
  refine ⟨native s, lift_scale pc path, c.ports.effect ?_ ?_, serial.pc,
    (preserved _ (by decide)).trans c.stack, ?_, ⟨preserved _ (by decide), preserved _ (by decide)⟩⟩
  · have ports0 : s.reg 12#5 = (l.slot d).base := by cases y <;> exact c.output
    have ports1 : s.reg 10#5 = (l.slot a).base := c.first
    have ports2 : s.reg 11#5 = (if y then l.p + 48#64 else l.p) := by cases y <;> exact c.secondArg
    have equation := congrArg₂ (Prod.mk : Nat → Nat → Nat × Nat) (serial.result false) (serial.result true)
    simp only [lane, BlsFp2MulFpStandard.RISCV64.offset, Crypto.HMACSHA256.regionSlice,
      Bool.false_eq_true, if_false,  BitVec.add_zero,
      destination, left, right, ports0, ports1, ports2] at equation
    cases y <;>
      simp only [childReference, readP, operand, slotValue, BlsFp2MulFp.reference, readFp2,
        BlsFp2Add.Coefficients.bytes, BlsFpNeg.ofLE_words, Bool.false_eq_true, if_false] <;>
      exact equation
  · intro p spill dest
    apply serial.unchanged
    rintro (stack | written)
    · have frame : BlsFp2MulFpStandard.RISCV64.totalStack s = below l 112 0 := c.frame 112
      exact spill (c.ctx.bounds.space.below_spill (c.fits (by decide : 112 ≤ 384)) (by decide)
        p (frame ▸ stack))
    · have result : s.reg 12 = (l.slot d).base := by cases y <;> exact c.output
      change (⟨s.reg 12,96⟩ : Region).Contains p at written
      rw [result] at written
      exact dest written
  · intro j
    apply preserved
    fin_cases j <;> decide

#print axioms resources

#print axioms execute

end Crypto.BlsMiller.RISCV64.Scale
