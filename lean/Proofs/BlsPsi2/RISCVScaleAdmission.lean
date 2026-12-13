import Proofs.BlsPsi2.RISCVScaleGrants

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp6Mul.RISCV64 (restricted_scope restrictMem restricted_read64)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (Words modulusWords)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
def scale_invocation {base : Addr} {c : Invocation base} {s t : CPU} (e : ScaleEntry c s t)
    (canonical : (Crypto.BlsFp6Neg.readFp2 t.mem (scratch c.cpu).base).canonical) :
    Crypto.BlsFp2MulFpStandard.RISCV64.Resources (Child.scale.base base) := by
  let g := scale_geometry e
  let w := scale_windows c
  have table : ReadSame t.mem c.cpu.mem (scalePool base c.cpu) :=
    fun p hp => e.ctx.constant p (.inr (.inr (.inl hp)))
  have literal : ReadSame t.mem c.cpu.mem (scalarArea base) :=
    fun p hp => e.ctx.constant p (.inl hp)
  have src : (Crypto.BlsFp2MulFpStandard.RISCV64.left t).base = (scratch c.cpu).base :=
    (congrArg Region.base g.src).trans (BitVec.add_zero _)
  have stackNoWrap : 112 ≤ (t.reg 2#5).toNat := by
    change 112 ≤ (t.reg 2).toNat
    rw [e.stack]
    have enough := c.stackAvailable
    change 1952 ≤ (c.cpu.reg 2).toNat at enough
    have stack := Crypto.HMACSHA256.frame_base_end (c.cpu.reg 2) 304 (by omega)
    change (c.cpu.reg 2 - 304#64).toNat + 304 = _ at stack
    omega
  refine {
    cpu := t, pc := e.pc, placed := scale_placed e,
    codeExtent := fun i => (scale_code_region e i).symm ▸ (e.ctx.mapped.sail (.scale i)).window.noWrap,
    alignedSP := g.alignedSP, stackNoWrap := stackNoWrap, linkAligned := g.alignedLink,
    alignedLeft := g.src.symm ▸ w.sourceAligned, alignedRight := g.scalar.symm ▸ c.scalarInput.aligned,
    alignedOut := g.dst.symm ▸ w.resultAligned, alignedTable := g.pool.symm ▸ c.scalePoolWindow.aligned,
    leftReadable := g.src.symm ▸ ⟨w.sourceValid, fun p hp =>
      e.ctx.canRead p (c.readStack p (scratch_inside c p (w.sourceInside p hp)))⟩,
    rightReadable := g.scalar.symm ▸ ⟨c.scalarInput.extent, fun p hp =>
      e.ctx.canRead p (c.readConstants p (.inl hp))⟩,
    tableReadable := g.pool.symm ▸ ⟨c.scalePoolWindow.extent, fun p hp =>
      e.ctx.canRead p (c.readConstants p (.inr (.inr (.inl hp))))⟩,
    stackReadable := g.stack.symm ▸ ⟨scale_frame_valid c, fun p hp =>
      e.ctx.canRead p (c.readStack p (scale_frame_inside c p hp))⟩,
    outExtent := g.dst.symm ▸ w.resultValid,
    writeStack := fun p hp => e.ctx.canWrite p (c.writeStack p (scale_frame_inside c p (g.stack ▸ hp))),
    writeOut := fun p hp => e.ctx.canWrite p (c.writePoint p (w.resultInside p (g.dst ▸ hp))),
    outSepLeft := by rw [g.dst, g.src]; exact scale_result_source c,
    outSepRight := fun p h => c.separated p (.inl (w.resultInside p (g.dst ▸ h.1))) (.inr (.inl (g.scalar ▸ h.2))),
    outSepCode := fun i p h => c.separated p (.inl (w.resultInside p (g.dst ▸ h.1)))
      (.inl ⟨.scale i, scale_code_region e i ▸ h.2⟩),
    outSepTable := fun p h => c.separated p (.inl (w.resultInside p (g.dst ▸ h.1)))
      (.inr (.inr (.inr (.inl (g.pool ▸ h.2))))),
    stackSepLeft := fun p h => scale_frame_scratch c p ⟨g.stack ▸ h.1,w.sourceInside p (g.src ▸ h.2)⟩,
    stackSepRight := fun p h => c.separated p (.inr (scale_frame_inside c p (g.stack ▸ h.1))) (.inr (.inl (g.scalar ▸ h.2))),
    stackSepCode := fun i p h => c.separated p (.inr (scale_frame_inside c p (g.stack ▸ h.1)))
      (.inl ⟨.scale i, scale_code_region e i ▸ h.2⟩),
    stackSepTable := fun p h => c.separated p (.inr (scale_frame_inside c p (g.stack ▸ h.1)))
      (.inr (.inr (.inr (.inl (g.pool ▸ h.2))))),
    stackSepOut := fun p h => c.pointStack p ⟨w.resultInside p (g.dst ▸ h.2),scale_frame_inside c p (g.stack ▸ h.1)⟩,
    poolMatches := ?_, leftCanonical := ?_, inverseMatches := ?_, rightCanonical := ?_
  }
  · rw [g.pool]
    exact (table.limbs c.scalePoolWindow.extent (by change 48 ≤ 56; decide)).trans c.scaleModulus
  · intro hi
    rcases canonical with ⟨lo, up⟩
    cases hi
    · change (readLimbs t.mem ((Crypto.BlsFp2MulFpStandard.RISCV64.left t).base + 0#64)).value < _
      rw [src, BitVec.add_zero]
      exact lo
    · change (readLimbs t.mem ((Crypto.BlsFp2MulFpStandard.RISCV64.left t).base + 48#64)).value < _
      rw [src]
      exact up
  · rw [g.pool]
    exact (table.word c.scalePoolWindow.extent 48 (by change 56 ≤ 56; decide)).trans c.scaleInverse
  · rw [g.scalar]
    change (Crypto.BlsFpMul.RISCV64.readLimbs t.mem (scalarArea base).base).value < _
    rw [literal.limbs c.scalarInput.extent (by change 48 ≤ 48; decide), c.scalarValue]
    decide +kernel

end Crypto.BlsPsi2.RISCV64
