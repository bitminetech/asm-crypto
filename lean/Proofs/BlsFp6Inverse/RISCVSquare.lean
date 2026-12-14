import Proofs.BlsFp6Inverse.RISCVChildBounds
import Proofs.BlsFp2SquareStandard.RISCVClipped
import Proofs.BlsFp6Inverse.RISCVInverseStage


set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

namespace Crypto.BlsFp6Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.BlsFp6Mul (reduced product_reference)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem view_read_coefficients view_register view_mem)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

namespace Square
export Crypto.BlsFp2SquareStandard.RISCV64 (Resources Invocation Image parameters extent)
end Square

private def squareOp : BlsFp2SquareStandard.Operation → BlsFp2MulStandard.Operation
  | .add => .add
  | .subtract => .subtract
  | .multiply => .multiply

private theorem square_pool {start child : CPU} (pc : child.pc = (anchor start riscvSquareDelta).pc)
    (o : Crypto.BlsFp2SquareStandard.Operation) : Crypto.BlsFp2SquareStandard.RISCV64.constants child o = arithmeticPool start (squareOp o) := by
  cases o <;> simp only [Crypto.BlsFp2SquareStandard.RISCV64.constants, arithmeticPool, pc, anchor, squareOp,
    Crypto.BlsFp2MulStandard.RISCV64.constants, BitVec.add_assoc] <;> rfl

theorem square_stack {origin child : CPU} {i : Fin 8} {src : Operand} {off : Nat}
    (entry : Entered origin child ⟨i, .square src⟩ off) :
    Crypto.BlsFp2SquareStandard.RISCV64.stack child = childFrame origin 384 := by
  change Region.mk (child.reg 2#5 - 384#64) 384 = Region.mk ((layout origin).workBase - 384#64) 384
  rw [entry.pointers.work]

noncomputable def square_invocation {base : Addr} (c : Invocation base) {child : CPU} {off : Nat}
    (i : Fin 8) (src : Operand) (entry : Entered c.cpu child ⟨i, .square src⟩ off)
    (ctx : Context c child) (even : off % 2 = 0) (source : Operand.work i ≠ src)
    (ready : reduced (read (layout c.cpu) child.mem src)) :
    Square.Invocation (Image.address c.cpu (.square .wrapper)) := by
  apply Crypto.BlsFp2SquareStandard.RISCV64.clipped
  let dst := Operand.work i
  have pc : child.pc = (anchor c.cpu riscvSquareDelta).pc := entry.pc
  have img (j : Square.Image) : j.addr child = (Image.square j).address c.cpu := by
    cases j <;> simp only [Image.address, Crypto.BlsFp2SquareStandard.RISCV64.Image.addr, pc]
  have si : Crypto.BlsFp2SquareStandard.RISCV64.input child = src.region (layout c.cpu) := by
    change (⟨child.reg 10#5, 96⟩ : Region) = _
    rw [entry.argument0 src rfl]
    rfl
  have sd : Crypto.BlsFp2SquareStandard.RISCV64.destination child = dst.region (layout c.cpu) := by
    change (⟨child.reg 11#5, 96⟩ : Region) = _
    rw [entry.argument1 dst rfl]
    rfl
  have st := square_stack entry
  have pool := square_pool pc
  have valid := valid_layout c
  have stackHeld (p : Addr) (yes : (Crypto.BlsFp2SquareStandard.RISCV64.stack child).Contains p) : (scope c.cpu).exclusive p :=
    .inr (child_inside c p (child_frame_inside c (by decide) p (st ▸ yes)))
  have dstHeld (p : Addr) (yes : (Crypto.BlsFp2SquareStandard.RISCV64.destination child).Contains p) : (scope c.cpu).exclusive p :=
    output_exclusive c i p (sd ▸ yes)
  have code (j : Square.Image) : Square.extent child j = (Image.square j).region c.cpu := by
    unfold Square.extent Image.region Image.bytes
    rw [img]
  have poolHeld (o : Crypto.BlsFp2SquareStandard.Operation) (p : Addr) (h : (Crypto.BlsFp2SquareStandard.RISCV64.constants child o).Contains p) :
      (scope c.cpu).shared p := .inr (.inl (.inr ⟨_, pool o ▸ h⟩))
  refine {
    cpu := child
    pc := pc
    placed := ⟨fun j => img j ▸ ctx.mapped.code (.square j),
      fun j => img j ▸ ctx.mapped.exec (.square j),
      fun j => img j ▸ ctx.mapped.aligned (.square j)⟩
    grants := {
      source := si.symm ▸ read_operand c ctx src
      table := fun o => (pool o).symm ▸ arithmetic_read c ctx (squareOp o)
      result := sd.symm ▸ write_operand c ctx i
      stackRead := st.symm ▸ child_read c ctx (by decide) (by decide)
      stackWrite := st.symm ▸ child_write c ctx (by decide) (by decide) }
    codeValid := fun j => (code j).symm ▸ (c.placement (.square j)).window.noWrap
    constantValid := fun o => (pool o).symm ▸ (c.arithmetic (squareOp o)).extent
    resultValid := sd.symm ▸ dst.valid valid
    stackValid := st.symm ▸ child_frame_valid c (by decide)
    stackSepCode := fun j p h => c.separated p (stackHeld p h.1) (.inl ⟨.square j, code j ▸ h.2⟩)
    stackSepPool := fun o p h => c.separated p (stackHeld p h.1) (poolHeld o p h.2)
    stackSepResult := fun p h => dst.outsideChild valid (sd ▸ h.2) (child_frame_inside c (by decide) p (st ▸ h.1))
    resultSepCode := fun j p h => c.separated p (dstHeld p h.1) (.inl ⟨.square j, code j ▸ h.2⟩)
    resultSepPool := fun o p h => c.separated p (dstHeld p h.1) (poolHeld o p h.2)
    inputValid := si.symm ▸ src.valid valid
    stackSepInput := fun p h => src.outsideChild valid (si ▸ h.2) (child_frame_inside c (by decide) p (st ▸ h.1))
    inputAlias := by rw [sd, si]; exact Operand.disjoint valid source
    inputCanonical := by rw [si]; exact ready
    alignedInput := si.symm ▸ address_aligned c src
    alignedResult := sd.symm ▸ address_aligned c dst
    modulusValue := fun o => (congrArg Region.base (pool o)).symm ▸ arithmetic_match c ctx (squareOp o)
    negInverseValue := (congrArg Region.base (pool .multiply)).symm ▸ arithmetic_inverse c ctx
    alignedStack := ?_
    alignedReturn := ?_ }
  · change (child.reg 2#5).toNat % 16 = 0
    rw [entry.pointers.work]
    have aligned := c.stackAligned
    have room := c.stackAvailable
    change 1840 ≤ _ at room
    have endpoint := Crypto.HMACSHA256.frame_base_end (c.cpu.reg 2) 592 (by omega)
    change (c.cpu.reg 2 - 592#64).toNat % 16 = 0
    omega
  · change (child.reg 1#5).toNat % 2 = 0
    rw [entry.link, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have codeEven := c.mapped.aligned .wrapper
    change c.cpu.pc.toNat % 2 = 0 at codeEven
    omega

end Crypto.BlsFp6Inverse.RISCV64
