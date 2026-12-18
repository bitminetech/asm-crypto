import Proofs.BlsMiller.RISCVCall
import Proofs.BlsFp2NegStandard.RISCVResult
import Proofs.BlsFp2NegStandard.RISCVRun

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 5200000

namespace Crypto.BlsMiller.RISCV64.Neg

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.BlsFp2Add.RISCV64 (reservedMemory)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.BlsFp2NegStandard.RISCV64
  (left destination constants stack Boundary Permissions subtracted firstMemory resultMemory
    high_distance readCoefficients serial_words serial observation run)

variable {k : Bool} {start s : CPU} {l : Layout} {own : Nat} {a b d : Slot}

theorem resources (c : Call k start l own s ⟨.neg,a,b,d⟩) : Boundary s ∧ Permissions s s := by
  have pc : s.pc = (anchor k start .neg).pc := c.pc
  have aReg : s.reg 10 = (l.slot a).base := c.first
  have dReg : s.reg 11 = (l.slot d).base := c.output
  have lhs : left s = l.slot a := by
    change (⟨s.reg 10,96⟩ : Region) = _
    rw [aReg]
    rfl
  have dst : destination s = l.slot d := by
    change (⟨s.reg 11,96⟩ : Region) = _
    rw [dReg]
    rfl
  have frame : stack s = below l 112 0 := c.frame 112
  have fits := c.fits (by decide : 112 ≤ 384)
  have pos : 0 < 112 := by decide
  have rights := c.frameRights (by decide : 112 ≤ 384) pos (by decide)
  have sp := c.ctx.bounds.space
  have pool := neg_table pc
  refine ⟨⟨(c.ctx.placed.neg pc).even .caller, c.link,
    dst.symm ▸ Layout.slot_valid sp.valid c.ports.output,
    lhs.symm ▸ Layout.slot_valid sp.valid c.ports.left,
    pool.symm ▸ c.ctx.bounds.negValid, frame.symm ▸ sp.below_valid fits pos,
    ?_,?_,?_,?_,?_,?_,?_⟩,
    ⟨lhs.symm ▸ c.left, pool.symm ▸ c.ctx.readNeg, dst.symm ▸ c.result,
      frame.symm ▸ rights.1,frame.symm ▸ rights.2⟩⟩
  · rw [frame,lhs]
    exact sp.below_slot fits pos c.ports.left
  · rw [frame,dst]
    exact sp.below_slot fits pos c.ports.output
  · rw [frame,pool]
    exact sp.below_fixed fits pos c.ctx.bounds.negFixed
  · rw [dst,pool]
    exact c.outSep c.ctx.bounds.negFixed
  · rw [dst,lhs]
    exact c.ports.leftSep
  · rw [lhs]
    exact ⟨c.operands.left.1,c.operands.left.2⟩
  · rw [pool]
    exact c.ctx.neg

private theorem result_frame (s : CPU) (b : Boundary s) (p : Addr)
    (dst : ¬(destination s).Contains p) (stk : ¬(stack s).Contains p) :
    (resultMemory s).cells p = s.mem.cells p := by
  have outputOutside : 96 ≤ (p - (destination s).base).toNat := by
    simpa only [destination] using caller_outside_delta _ b.dstValid p dst
  have stackOutside : 112 ≤ (p - (stack s).base).toNat := by
    simpa only [stack] using caller_outside_delta _ b.stackValid p stk
  calc
    _ = (firstMemory s).cells p := by
      unfold resultMemory
      exact writeWords_outside (firstMemory s) ((destination s).base + 48#64)
        (nthWord (subtracted s).c1) 6 p (high_distance outputOutside)
    _ = (reservedMemory s).cells p := by
      unfold firstMemory
      exact writeWords_outside (reservedMemory s) (destination s).base
        (nthWord (subtracted s).c0) 6 p (Nat.le_trans (by decide : 48 ≤ 96) outputOutside)
    _ = _ := by
      unfold reservedMemory
      unfold stack at stackOutside
      exact writeWords_outside s.mem (Crypto.Poly1305.RISCV64.savedBase s)
        (fun i => s.reg (frameSlot i).register) 13 p
        (Nat.le_trans (by decide : 104 ≤ 112) stackOutside)

theorem execute (c : Call k start l own s ⟨.neg,a,b,d⟩) :
    Returns k start l s ⟨.neg,a,b,d⟩ (observation s) := by
  obtain ⟨bound,rights⟩ := resources c
  have pc : s.pc = (anchor k start .neg).pc := c.pc
  have path := run bound (c.ctx.placed.neg pc) rights
  have result := serial s bound
  refine ⟨_,lift_neg pc path,c.ports.effect ?_ ?_,result.pc,result.stack.trans c.stack,
    result.restored,result.fixed _ (by decide),result.fixed _ (by decide)⟩
  · have h := (congrArg BlsFp2Add.Coefficients.values (serial_words s)).trans
      (BlsFp2NegStandard.coefficients_reference _ bound.canonicalLeft)
    have aReg : (left s).base = (l.slot a).base := c.first
    have dReg : (destination s).base = (l.slot d).base := c.output
    rw [aReg,dReg] at h
    rw [result.memory]
    exact h
  · intro p spill dest
    rw [result.memory]
    apply result_frame s bound p
    · have dReg : s.reg 11#5 = (l.slot d).base := c.output
      unfold destination
      rw [dReg]
      exact dest
    · have frame : stack s = below l 112 0 := c.frame 112
      rw [frame]
      exact fun h => spill (c.ctx.bounds.space.below_spill
        (c.fits (by decide : 112 ≤ 384)) (by decide) p h)

#print axioms resources
#print axioms execute

end Crypto.BlsMiller.RISCV64.Neg
