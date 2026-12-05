import Proofs.BlsFp12Square.RISCVBinary
import Proofs.BlsFp6MulV.RISCVTrace

namespace Crypto.BlsFp12Square.RISCV64.Rotate

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp12Mul (value_rotate)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (fullRegion readFp6)
open Crypto.BlsFp6Mul (fromFp6 toFp6)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6MulV.RISCV64
  (input output table Boundary Run observation complete rotated_words kept_frame calleeAddr)

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

theorem execution {base : Addr} (c : Invocation base) {s : CPU} (i : Fin 3) (a : Operand)
    (here : Located c.cpu s ⟨.scratch i, .rotate a⟩) (loaded : Placed c.cpu s)
    (ctx : Context c.cpu s) (can : (readFp6 s.mem (a.address (layout c.cpu))).canonical) :
    Path c.cpu s (observation s) (complete s) ∧ ChildResult c.cpu s (complete s) ⟨.scratch i, .rotate a⟩ ∧
      Boundary s ∧ Run s := by
  have pc : s.pc = (anchor c.cpu .rotate).pc := here.pc
  have childPC := BlsFp6MulV.RISCV64.child_pc s (BlsFp6MulV.RISCV64.entered_effect s)
  have addr (image : BlsFp6MulV.RISCV64.Image) : image.addr s = (Image.rotation image).addr c.cpu := by
    cases image with
    | wrapper => exact pc
    | child nested =>
      cases nested <;> simp only [BlsFp6MulV.RISCV64.Image.addr, BlsFp2MulNr.RISCV64.Image.addr, childPC, calleeAddr, Image.addr, pc]
  have placed : BlsFp6MulV.RISCV64.Placed s s :=
    ⟨fun j => (addr j).symm ▸ loaded.image (.rotation j),
      fun j => (addr j).symm ▸ loaded.exec (.rotation j),
      fun j => (addr j).symm ▸ loaded.even (.rotation j)⟩
  have src : input s = a.address (layout c.cpu) := here.first
  have dst : output s = workAt (layout c.cpu) i := here.output
  have tableEq : table s = shortPool c.cpu := by
    rw [table, calleeAddr, pc]
    simp only [shortPool, constants, BlsFp6Mul.RISCV64.constants, anchor, slice, BitVec.add_zero, BitVec.add_assoc]
    rfl
  have stackChild : BlsFp6MulV.RISCV64.stack s = slice (layout c.cpu).child 896 368 := by
    change (⟨s.reg 2#5 - 368#64, 368⟩ : Region) = ⟨c.cpu.reg 2#5 - 2240#64 + 896#64, 368⟩
    rw [here.stack]
    apply congrArg (fun p => Region.mk p 368)
    change c.cpu.reg 2#5 - 976#64 - 368#64 = _
    bv_omega
  have stackParent : BlsFp6MulV.RISCV64.stack s = slice (stack c.cpu) 896 368 := by
    rw [stackChild, child_slice]
    simp [slice, BitVec.add_zero]
  have inChild (p : Addr) (hit : (BlsFp6MulV.RISCV64.stack s).Contains p) : (layout c.cpu).child.Contains p := by
    have valid : (layout c.cpu).child.Valid := by
      rw [child_slice]
      exact slice_valid _ _ _ c.stackValid (by change 1264 ≤ 2240; decide) (by decide)
    exact slice_inside _ _ _ valid (by change 896 + 368 ≤ 1264; decide) (by decide) p (stackChild ▸ hit)
  have inside (p : Addr) (hit : (table s).Contains p) : (constants c.cpu).Contains p :=
    short_pool_inside c p (tableEq ▸ hit)
  have bnd : Boundary s := by
    refine {
      evenPC := placed.even .wrapper
      evenReturn := here.link
      stackValid := stackParent.symm ▸ slice_valid _ _ _ c.stackValid (by change 896+368 ≤ 2240; decide) (by decide)
      sourceValid := src.symm ▸ operand_valid (valid_layout c) a
      resultValid := dst.symm ▸ work_valid (valid_layout c) i
      tableValid := tableEq.symm ▸ slice_valid _ _ _ c.poolValid (by change 48 ≤ 56; decide) (by decide)
      shares := ?_
      stackSource := ?_
      stackResult := ?_
      stackTable := fun p h => c.stackPool p ⟨child_inside c p (inChild p h.1), inside p h.2⟩
      resultTable := ?_
      canonical := src.symm ▸ can
      modulus := ?_
    }
    · rw [src, dst]
      exact operand_alias c i a
    · rw [src]
      exact fun p h => child_operand c a p ⟨inChild p h.1, h.2⟩
    · rw [dst]
      exact fun p h => child_operand c (.scratch i) p ⟨inChild p h.1, h.2⟩
    · rw [dst]
      exact fun p h => c.stackPool p
        ⟨work_inside c p (Crypto.BlsFp12Square.work_inside (valid_layout c) i p h.1), inside p h.2⟩
    · rw [tableEq]
      change readWords s.mem ((constants c.cpu).base + 0#64) = _
      rw [BitVec.add_zero]
      exact ctx.modulus
  have grants : BlsFp6MulV.RISCV64.Permissions s s := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact src.symm ▸ operand_read c ctx a
    · exact dst.symm ▸ operand_write c ctx i
    · rw [tableEq]
      exact fun o align fit => ctx.grants _ (shifted_read c.grantsPool 0 48 (by decide) (by change 48 ≤ 56; decide) o align fit)
    · rw [stackParent]
      exact fun o align fit => ctx.grants _ (shifted_read c.readStack 896 368 (by decide) (by change 896+368 ≤ 2240; decide) o align fit)
    · rw [stackParent]
      exact fun o align fit => ctx.grants _ (shifted_write c.writeStack 896 368 (by decide) (by change 896+368 ≤ 2240; decide) o align fit)
  have native := BlsFp6MulV.RISCV64.run s bnd placed grants
  have path := lift_rotate addr native.path
  refine ⟨path, ⟨⟨?_, ?_⟩, native.abi.returns, native.abi.stack, native.abi.saved 2,
    native.abi.saved 3, native.abi.saved 4, path.platform loaded _ (.inl rfl), path.platform loaded _ (.inr rfl)⟩, bnd, native⟩
  · change (readFp6 (complete s).mem (workAt (layout c.cpu) i)).values = _
    rw [← dst, native.abi.memory, rotated_words s bnd native.child native.rotation, src]
    change (BlsFp6MulV.rotate (readFp6 s.mem (a.address (layout c.cpu)))).values =
      fromFp6 (toFp6 (readFp6 s.mem (a.address (layout c.cpu))).bytes).mulByV
    exact (BlsFp6MulV.coefficients_reference _ can).trans (value_rotate _ can).symm
  · intro p childAway outputAway
    have noStack : ¬(BlsFp6MulV.RISCV64.stack s).Contains p := fun h => childAway (inChild p h)
    have noOutput : ¬(fullRegion (output s)).Contains p := by
      rw [dst]; exact outputAway
    rw [native.abi.memory, native.rotation.memory]
    refine (BlsFp6MulV.rotation_outside _ _ _ _ p bnd.resultValid noOutput).trans
      ((native.child.outside p ?_ ?_).trans ?_)
    · exact fun h => noStack (slice_inside _ 0 160 bnd.stackValid (by change 160 ≤ 368; decide) (by decide) _ h)
    · exact fun h => noStack (slice_inside _ 160 96 bnd.stackValid (by change 160+96 ≤ 368; decide) (by decide) _ h)
    · exact kept_frame _ bnd p (fun h => noStack (slice_inside _ 256 112 bnd.stackValid
        (by change 256+112 ≤ 368; decide) (by decide) _ h))

end Crypto.BlsFp12Square.RISCV64.Rotate
