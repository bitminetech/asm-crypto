import Proofs.BlsFp12MulLine.RISCVBinary
import Proofs.BlsFp6MulV.RISCVTrace

namespace Crypto.BlsFp12MulLine.RISCV64.Rotate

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

theorem execution {base : Addr} (c : Invocation base) {s : CPU} (d a : Fp6Slot)
    (here : Located c.cpu s (.fp6 d (.rotate a))) (loaded : Placed c.cpu s)
    (ctx : Context c.cpu s) (can : (readFp6 s.mem (a.address (layout c.cpu))).canonical) :
    Path c.cpu s (observation s) (complete s) ∧ ChildResult c.cpu s (complete s) (.fp6 d (.rotate a)) ∧
      Boundary s ∧ Run s := by
  have pc : s.pc = (anchor c.cpu .rotate6).pc := here.pc
  have childPC := BlsFp6MulV.RISCV64.child_pc s (BlsFp6MulV.RISCV64.entered_effect s)
  have addr (image : BlsFp6MulV.RISCV64.Image) : image.addr s = (Image.rotation6 image).addr c.cpu := by
    cases image with
    | wrapper => exact pc
    | child nested =>
      cases nested <;> simp only [BlsFp6MulV.RISCV64.Image.addr, BlsFp2MulNr.RISCV64.Image.addr, childPC, calleeAddr, Image.addr, pc]
  have placed : BlsFp6MulV.RISCV64.Placed s s :=
    ⟨fun j => (addr j).symm ▸ loaded.image (.rotation6 j),
      fun j => (addr j).symm ▸ loaded.exec (.rotation6 j),
      fun j => (addr j).symm ▸ loaded.even (.rotation6 j)⟩
  have src : input s = a.address (layout c.cpu) := here.first
  have dst : output s = d.address (layout c.cpu) := here.output
  have tableEq : table s = shortPool c.cpu := by
    rw [short_pool_base, table, calleeAddr, pc]
    simp only [shortPool, constants, BlsFp6Mul.RISCV64.constants, anchor, slice, BitVec.add_zero, BitVec.add_assoc]
    rfl
  have stackChild : BlsFp6MulV.RISCV64.stack s = slice (layout c.cpu).child 16 368 := by
    change (⟨s.reg 2#5 - 368#64, 368⟩ : Region) = ⟨c.cpu.reg 2#5 - 1840#64 + 16#64, 368⟩
    rw [here.stack]
    apply congrArg (fun p => Region.mk p 368)
    change c.cpu.reg 2#5 - 1456#64 - 368#64 = _
    bv_omega
  have stackParent : BlsFp6MulV.RISCV64.stack s = slice (stack c.cpu) 16 368 := by
    rw [stackChild, child_slice]
    simp [slice, BitVec.add_zero]
  have inChild (p : Addr) (hit : (BlsFp6MulV.RISCV64.stack s).Contains p) : (layout c.cpu).child.Contains p := by
    have valid : (layout c.cpu).child.Valid := by
      rw [child_slice]
      exact slice_valid _ _ _ c.stackValid (by change 384 ≤ 1840; decide) (by decide)
    exact slice_inside _ _ _ valid (by change 16 + 368 ≤ 384; decide) (by decide) p (stackChild ▸ hit)
  have inside (p : Addr) (hit : (table s).Contains p) : (constants c.cpu).Contains p :=
    short_pool_inside c p (tableEq ▸ hit)
  have bnd : Boundary s := by
    refine {
      evenPC := placed.even .wrapper
      evenReturn := here.link
      stackValid := stackParent.symm ▸ slice_valid _ _ _ c.stackValid (by change 16+368 ≤ 1840; decide) (by decide)
      sourceValid := src.symm ▸ a.valid (valid_layout c)
      resultValid := dst.symm ▸ d.valid (valid_layout c)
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
      exact Fp6Slot.alias (valid_layout c) d a
    · rw [src]
      exact fun p h => a.child_apart (valid_layout c) p ⟨inChild p h.1, h.2⟩
    · rw [dst]
      exact fun p h => d.child_apart (valid_layout c) p ⟨inChild p h.1, h.2⟩
    · rw [dst]
      intro p h
      exact (wide_output_held c d p h.1).elim
        (fun buffer => c.statePool p ⟨buffer, inside p h.2⟩)
        (fun stk => c.stackPool p ⟨stk, inside p h.2⟩)
    · rw [tableEq]
      change readWords s.mem ((constants c.cpu).base + 0#64) = _
      rw [BitVec.add_zero]
      exact ctx.modulus
  have grants : BlsFp6MulV.RISCV64.Permissions s s := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact src.symm ▸ wide_read c ctx a
    · exact dst.symm ▸ wide_write c ctx d
    · rw [tableEq]
      exact fun o align fit => ctx.grants _ (shifted_read c.grantsPool 0 48 (by decide) (by change 48 ≤ 56; decide) o align fit)
    · rw [stackParent]
      exact fun o align fit => ctx.grants _ (shifted_read c.readStack 16 368 (by decide) (by change 16+368 ≤ 1840; decide) o align fit)
    · rw [stackParent]
      exact fun o align fit => ctx.grants _ (shifted_write c.writeStack 16 368 (by decide) (by change 16+368 ≤ 1840; decide) o align fit)
  have native := BlsFp6MulV.RISCV64.run s bnd placed grants
  have path := lift_rotate6 addr native.path
  refine ⟨path, ⟨⟨?_, ?_⟩, native.abi.returns, native.abi.stack, native.abi.saved 2,
    native.abi.saved 3, native.abi.saved 4, path.platform loaded _ (.inl rfl), path.platform loaded _ (.inr rfl)⟩, bnd, native⟩
  · refine ⟨(read6 (layout c.cpu) s.mem a).mulByV, ?_, ?_⟩
    · simp only [Op6.eval, slots_read6]
      rfl
    · change (readFp6 (complete s).mem (d.address (layout c.cpu))).values = _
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

end Crypto.BlsFp12MulLine.RISCV64.Rotate
