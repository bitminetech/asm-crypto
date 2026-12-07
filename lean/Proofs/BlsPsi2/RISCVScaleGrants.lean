import Proofs.BlsPsi2.RISCVScaleParameters

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)

theorem scale_result_source {base : Addr} (c : Invocation base) :
    (temporary (pointArea c.cpu).base).Disjoint (affineArea (scratch c.cpu).base 0) := by
  let win := scale_windows c
  exact fun p h => c.pointStack p ⟨win.resultInside p h.1,scratch_inside c p (win.sourceInside p h.2)⟩

theorem scale_grants {base : Addr} {c : Invocation base} {s t : CPU} (e : ScaleEntry c s t) :
    Crypto.BlsFp2MulFp.RISCV64.Permissions (scaleView t) (scaleView t) := by
  let geo := scale_geometry e
  let win := scale_windows c
  have dst (p : Addr) (hp : (temporary (pointArea c.cpu).base).Contains p) :
      (scaleScope t).exclusive p := by
    rw [← scale_scope_same]
    exact .inl (geo.dst.symm ▸ hp)
  have src (p : Addr) (hp : (affineArea (scratch c.cpu).base 0).Contains p) :
      (scaleScope t).protected p := by
    rw [← scale_scope_same]
    refine .inl (.inr (.inr ⟨.inl (geo.src.symm ▸ hp),?_⟩))
    intro same
    exact scale_result_source c p ⟨geo.dst ▸ same,hp⟩
  have scalar (p : Addr) (hp : (scalarArea base).Contains p) : (scaleScope t).protected p := by
    rw [← scale_scope_same]
    by_cases out : (Crypto.BlsFp2MulFp.RISCV64.destination (scaleView t)).Contains p
    · exact .inr (.inl out)
    · exact .inl (.inr (.inr ⟨.inr (geo.scalar.symm ▸ hp),out⟩))
  have literal (p : Addr) (hp : (scalePool base c.cpu).Contains p) : (scaleScope t).protected p := by
    rw [← scale_scope_same]
    exact .inl (.inr (.inl (geo.pool.symm ▸ hp)))
  have stack (p : Addr) (hp : (scaleFrame c.cpu).Contains p) : (scaleScope t).exclusive p := by
    rw [← scale_scope_same]
    exact .inr (geo.stack.symm ▸ hp)
  constructor
  · rw [geo.src]
    apply narrow_read_window win.sourceValid src
    exact range_read win.sourceValid win.sourceAligned
      (fun p hp => e.ctx.canRead p (c.readStack p (scratch_inside c p (win.sourceInside p hp))))
  · rw [geo.scalar]
    apply narrow_read_window c.scalarInput.extent scalar
    exact range_read c.scalarInput.extent c.scalarInput.aligned (fun p hp => e.ctx.canRead p (c.readConstants p (.inl hp)))
  · rw [geo.pool]
    apply narrow_read_window c.scalePoolWindow.extent literal
    exact range_read c.scalePoolWindow.extent c.scalePoolWindow.aligned
      (fun p hp => e.ctx.canRead p (c.readConstants p (.inr (.inr (.inl hp)))))
  · rw [geo.dst]
    apply narrow_write_window win.resultValid dst
    exact range_write win.resultValid win.resultAligned (fun p hp => e.ctx.canWrite p (c.writePoint p (win.resultInside p hp)))
  · rw [geo.stack]
    apply narrow_read_window (scale_frame_valid c) (fun p h => .inr (stack p h))
    exact range_read (scale_frame_valid c) win.frameAligned
      (fun p hp => e.ctx.canRead p (c.readStack p (scale_frame_inside c p hp)))
  · rw [geo.stack]
    apply narrow_write_window (scale_frame_valid c) stack
    exact range_write (scale_frame_valid c) win.frameAligned
      (fun p hp => e.ctx.canWrite p (c.writeStack p (scale_frame_inside c p hp)))

end Crypto.BlsPsi2.RISCV64
