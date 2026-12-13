import Proofs.BlsPsi2.RISCVNegInput
import Proofs.BlsFp2NegStandard.RISCVOutput

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.BlsFpSub.RISCV64 (readLimbs)

theorem neg_placement {base : Addr} {c : Invocation base} {s t : CPU} (e : NegEntry c s t) :
    Crypto.BlsFp2NegStandard.RISCV64.Placed t t := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [neg_image_address (origin := c.cpu) e.pc]
    exact e.ctx.mapped.loaded (.negate i)
  · intro i
    rw [neg_image_address (origin := c.cpu) e.pc]
    exact (e.ctx.mapped.sail (.negate i)).executable
  · intro i
    rw [neg_image_address (origin := c.cpu) e.pc]
    exact (e.ctx.mapped.grants (.negate i)).align

private theorem neg_source_inside {base : Addr} (c : Invocation base) (p : Addr)
    (h : (affineArea (scratch c.cpu).base 1).Contains p) : (scratch c.cpu).Contains p := by
  have shape : xyArea (scratch c.cpu).base = scratch c.cpu := by rw [scratch_shape]; rfl
  exact shape ▸ affine_inside (shape.symm ▸ (scratch_window c).extent) 1 p h

private theorem neg_source_valid {base : Addr} (c : Invocation base) : (affineArea (scratch c.cpu).base 1).Valid := by
  have shape : xyArea (scratch c.cpu).base = scratch c.cpu := by rw [scratch_shape]; rfl
  exact affine_valid (shape.symm ▸ (scratch_window c).extent) 1

private theorem neg_source_aligned {base : Addr} (c : Invocation base) :
    (affineArea (scratch c.cpu).base 1).base.toNat % 8 = 0 := by
  change ((scratch c.cpu).base+96#64).toNat % 8 = 0
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  have a := (scratch_window c).aligned
  change ((scratch c.cpu).base.toNat+96) % 8 = 0
  omega

set_option maxRecDepth 14000 in
theorem neg_boundary {base : Addr} {c : Invocation base} {s t : CPU} (e : NegEntry c s t)
    (canonical : (Crypto.BlsFp2NegStandard.RISCV64.readCoefficients t.mem (Crypto.BlsFp2NegStandard.RISCV64.left t).base).canonical) :
    Crypto.BlsFp2NegStandard.RISCV64.Boundary t := by
  let g := neg_geometry e
  let w := scale_windows c
  have pool : ReadSame t.mem c.cpu.mem (negatePool base c.cpu) :=
    fun p hp => e.ctx.constant p (.inr (.inr (.inr (.inl hp))))
  refine {
    even := (neg_placement e).even .caller, linked := g.linkAligned,
    dstValid := g.output.symm ▸ w.resultValid, leftValid := g.source.symm ▸ neg_source_valid c,
    tableValid := g.table.symm ▸ c.negatePoolWindow.extent, stackValid := g.stack.symm ▸ neg_frame_valid c,
    stackLeft := ?_, stackOutput := ?_, stackPool := ?_, dstPool := ?_, disjointInput := ?_,
    canonicalLeft := canonical, modulus := ?_
  }
  · rw [g.stack,g.source]
    exact fun p h => neg_frame_scratch c p ⟨h.1,neg_source_inside c p h.2⟩
  · rw [g.stack,g.output]
    exact fun p h => c.pointStack p ⟨w.resultInside p h.2,neg_frame_inside c p h.1⟩
  · rw [g.stack,g.table]
    exact fun p h => c.separated p (.inr (neg_frame_inside c p h.1)) (.inr (.inr (.inr (.inr (.inl h.2)))))
  · rw [g.output,g.table]
    exact fun p h => c.separated p (.inl (w.resultInside p h.1)) (.inr (.inr (.inr (.inr (.inl h.2)))))
  · rw [g.output,g.source]
    exact fun p h => c.pointStack p ⟨w.resultInside p h.1,scratch_inside c p (neg_source_inside c p h.2)⟩
  · rw [g.table]
    exact (pool.limbs c.negatePoolWindow.extent (by change 48 ≤ 48; decide)).trans c.negateModulus

theorem neg_permissions {base : Addr} {c : Invocation base} {s t : CPU} (e : NegEntry c s t) :
    Crypto.BlsFp2NegStandard.RISCV64.Permissions t t := by
  let g := neg_geometry e
  let w := scale_windows c
  constructor
  · rw [g.source]
    exact range_read (neg_source_valid c) (neg_source_aligned c)
      (fun p hp => e.ctx.canRead p (c.readStack p (scratch_inside c p (neg_source_inside c p hp))))
  · rw [g.table]
    exact range_read c.negatePoolWindow.extent c.negatePoolWindow.aligned
      (fun p hp => e.ctx.canRead p (c.readConstants p (.inr (.inr (.inr (.inl hp))))))
  · rw [g.output]
    exact range_write w.resultValid w.resultAligned (fun p hp => e.ctx.canWrite p (c.writePoint p (w.resultInside p hp)))
  · rw [g.stack]
    exact range_read (neg_frame_valid c) g.stackAligned
      (fun p hp => e.ctx.canRead p (c.readStack p (neg_frame_inside c p hp)))
  · rw [g.stack]
    exact range_write (neg_frame_valid c) g.stackAligned
      (fun p hp => e.ctx.canWrite p (c.writeStack p (neg_frame_inside c p hp)))

end Crypto.BlsPsi2.RISCV64
