import Proofs.BlsG2Affine.RISCVChildBounds
import Proofs.BlsG2Affine.RISCVChildReplay
import Proofs.BlsG2Affine.RISCVInverseStage
import Proofs.BlsFp2SquareStandard.RISCVEqual

namespace Crypto.BlsG2Affine.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFp2Inverse.RISCV64 (range_read)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.HMACSHA256 (frame_base_end)

set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

def square_resources {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (output a : Operand) {off : Nat}
    (entry : Entered c.cpu s ⟨output, .square a⟩ off)
    (even : off % 2 = 0)
    (dstAllowed : (⟨output, .square a⟩ : Site).destination.buffer ≠ .input)
    (readA : a.buffer ≠ .output)
    (apartA : (⟨output, .square a⟩ : Site).destination ≠ a)
    (canonA : reduced (read (layout c.cpu) s.mem a))
     :
    Crypto.BlsFp2SquareStandard.RISCV64.Resources (anchor c.cpu riscvSquareDelta).pc := by
  let dest := (⟨output, .square a⟩ : Site).destination
  have dst : Crypto.BlsFp2SquareStandard.RISCV64.destination s = dest.area (layout c.cpu) := by
    change (⟨s.reg 11#5, 96⟩ : Region) = _
    rw [entry.argument1 dest rfl]
    rfl
  have left : Crypto.BlsFp2SquareStandard.RISCV64.input s = a.area (layout c.cpu) := by
    change (⟨s.reg 10#5, 96⟩ : Region) = _
    rw [entry.argument0 a rfl]
    rfl
  have stack : Crypto.BlsFp2SquareStandard.RISCV64.stack s = childFrame c.cpu 384 := by
    change (⟨s.reg 2#5 - 384#64, 384⟩ : Region) = _
    rw [entry.pointers.work]
    rfl
  have under (p : Addr) (h : (Crypto.BlsFp2SquareStandard.RISCV64.stack s).Contains p) :
      (layout c.cpu).child.Contains p := child_frame_inside c (by decide) p (stack ▸ h)
  have atImage (im : Crypto.BlsFp2SquareStandard.RISCV64.Image) : im.addr s = (Image.square im).address c.cpu := by
    cases im <;> simp only [Operation.riscvDelta, Crypto.BlsFp2SquareStandard.RISCV64.Image.addr, Image.address, entry.pc]
  have code (im : Crypto.BlsFp2SquareStandard.RISCV64.Image) :
      Crypto.BlsFp2SquareStandard.RISCV64.extent s im = (Image.square im).region c.cpu := by
    unfold Crypto.BlsFp2SquareStandard.RISCV64.extent
    rw [atImage]
    rfl
  have pool (op) : Crypto.BlsFp2SquareStandard.RISCV64.constants s op = squarePool c.cpu op := by
    have pc : s.pc = (anchor c.cpu riscvSquareDelta).pc := entry.pc
    cases op <;> simp only [Crypto.BlsFp2SquareStandard.RISCV64.constants, squarePool, pc]
  have poolHeld (op) (p : Addr) (hit : (Crypto.BlsFp2SquareStandard.RISCV64.constants s op).Contains p) :
      constants c.cpu p := .inr (.inr ⟨op, pool op ▸ hit⟩)
  have poolStable (op) : ReadSame s.mem c.cpu.mem (squarePool c.cpu op) := fun p held =>
    ctx.constant p (poolHeld op p ((pool op).symm ▸ held))
  have aligned : (s.reg 2#5).toNat % 16 = 0 := by
    rw [entry.pointers.work]
    have baseAligned := c.stackAligned
    have available := c.stackAvailable
    change 1648 ≤ _ at available
    change (c.cpu.reg 2 - 400#64).toNat % 16 = 0
    have ends := frame_base_end (c.cpu.reg 2) 400 (by omega)
    omega
  have alignedReturn : (s.reg 1#5).toNat % 2 = 0 := by
    rw [entry.link, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have aligned := c.mapped.aligned .wrapper
    change c.cpu.pc.toNat % 2 = 0 at aligned
    omega
  have codeValid (im : Crypto.BlsFp2SquareStandard.RISCV64.Image) : (Crypto.BlsFp2SquareStandard.RISCV64.extent s im).Valid :=
    (code im).symm ▸ (c.placement (.square im)).window.noWrap
  refine {
    cpu := s
    pc := entry.pc
    placed := ⟨fun im => (atImage im).symm ▸ ctx.mapped.code (.square im),
      fun im => (atImage im).symm ▸ ctx.mapped.exec (.square im),
      fun im => (atImage im).symm ▸ ctx.mapped.aligned (.square im)⟩
    grants := ?_
    codeValid := codeValid
    constantValid := fun op => (pool op).symm ▸ (c.squarePoolWindow op).extent
    inputValid := left.symm ▸ a.valid (valid_layout c)

    resultValid := dst.symm ▸ dest.valid (valid_layout c)
    stackValid := stack.symm ▸ child_frame_valid c (by decide)
    stackSepCode := fun im p h => c.separated p (.inr (child_inside c p (under p h.1))) (.inl ⟨.square im, code im ▸ h.2⟩)
    stackSepPool := fun op p h => c.separated p (.inr (child_inside c p (under p h.1))) (.inr (.inl (poolHeld op p h.2)))
    stackSepInput := fun p h => a.outsideChild (valid_layout c) (left ▸ h.2) (under p h.1)

    stackSepResult := fun p h => dest.outsideChild (valid_layout c) (dst ▸ h.2) (under p h.1)
    resultSepCode := fun im p h => c.separated p (output_exclusive c dest dstAllowed p (dst ▸ h.1)) (.inl ⟨.square im, code im ▸ h.2⟩)
    resultSepPool := fun op p h => c.separated p (output_exclusive c dest dstAllowed p (dst ▸ h.1)) (.inr (.inl (poolHeld op p h.2)))
    inputAlias := dst.symm ▸ left.symm ▸ Operand.disjoint (valid_layout c) apartA
    inputCanonical := ?_

    alignedStack := aligned
    alignedReturn := alignedReturn
    alignedResult := dst.symm ▸ address_aligned c dest
    alignedInput := left.symm ▸ address_aligned c a

    modulusValue := ?_
    negInverseValue := ?_ }
  · refine ⟨left.symm ▸ read_operand c ctx a readA,
      ?_, dst.symm ▸ write_operand c ctx dest dstAllowed,
      stack.symm ▸ child_read c ctx (by decide : 384 ≤ 1248) (by decide),
      stack.symm ▸ child_write c ctx (by decide : 384 ≤ 1248) (by decide)⟩
    intro op
    rw [pool]
    exact range_read (c.squarePoolWindow op).extent (c.squarePoolWindow op).aligned
      (fun p held => ctx.canRead p (c.readConstants p (poolHeld op p ((pool op).symm ▸ held))))
  · rw [left]
    exact canonA

  · intro op
    rw [pool]
    exact ((poolStable op).limbs (c.squarePoolWindow op).extent
      (by cases op <;> first | exact Nat.le_refl 48 | exact (by decide : 48 ≤ 56))).trans (c.squareModulus op)
  · rw [pool]
    exact ((poolStable .multiply).word (c.squarePoolWindow .multiply).extent 48 (Nat.le_refl 56)).trans c.squareInverse

end Crypto.BlsG2Affine.RISCV64
