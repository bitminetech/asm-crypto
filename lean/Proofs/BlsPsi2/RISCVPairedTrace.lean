import Proofs.BlsPsi2.RISCVOuter

namespace Crypto.BlsPsi2.RISCV64

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (observations)

private theorem scale_same {base : Addr} {c d : Invocation base} {a b : CPU}
    (x : ScaleEntry c a (scaleCPU a)) (y : ScaleEntry d b (scaleCPU b))
    (l : AffineResult (affineCall c) a) (r : AffineResult (affineCall d) b)
    (same : SamePublic c.cpu d.cpu) : scaleEvents a = scaleEvents b := by
  have cx : (Crypto.BlsFp2MulFp.RISCV64.inputCoefficients (scaleCPU a).mem (scratch c.cpu).base).canonical := by
    rw [x.mem]
    exact output_first l
  have cy : (Crypto.BlsFp2MulFp.RISCV64.inputCoefficients (scaleCPU b).mem (scratch d.cpu).base).canonical := by
    rw [y.mem]
    exact output_first r
  have stack := congrArg (· - 304#64) same.2.1
  have point := congrArg (· + 192#64) same.2.2.1
  have src : (scratch c.cpu).base = (scratch d.cpu).base := by rw [scratch_shape,scratch_shape]; exact stack
  have dst : (temporary (pointArea c.cpu).base).base = (temporary (pointArea d.cpu).base).base := point
  have pub : Crypto.BlsFp2MulFp.RISCV64.SamePublic (scaleView (scaleCPU a)) (scaleView (scaleCPU b)) := by
    refine ⟨x.pc.trans y.pc.symm, x.stack.trans (stack.trans y.stack.symm), x.dst.trans (dst.trans y.dst.symm),
      x.src.trans (src.trans y.src.symm),x.scalar.trans y.scalar.symm,x.exit.trans y.exit.symm⟩
  exact Crypto.BlsFp2MulFp.RISCV64.public_trace (scale_invocation x cx) (scale_invocation y cy) pub

private theorem negate_same {base : Addr} {c d : Invocation base} {a b u v : CPU}
    (l : AffineResult (affineCall c) a) (r : AffineResult (affineCall d) b)
    (x : Outer c a u) (y : Outer d b v) (same : SamePublic c.cpu d.cpu) : negEvents u = negEvents v := by
  have cx := neg_source_value l x.scaleEntry x.scale
  have cy := neg_source_value r y.scaleEntry y.scale
  have stack := congrArg (· - 304#64) same.2.1
  have dst : (temporary (pointArea c.cpu).base).base = (temporary (pointArea d.cpu).base).base :=
    congrArg (· + 192#64) same.2.2.1
  have src : (affineArea (scratch c.cpu).base 1).base = (affineArea (scratch d.cpu).base 1).base := by
    rw [scratch_shape,scratch_shape]
    exact congrArg (fun sp => (affineArea sp 1).base) stack
  have ex := x.negEntry
  have ey := y.negEntry
  have pub : Crypto.BlsFp2Neg.RISCV64.SamePublic (negInput u) (negInput v) :=
    ⟨ex.pc.trans ey.pc.symm,ex.stack.trans (stack.trans ey.stack.symm),ex.link.trans ey.link.symm,
      ex.dst.trans (dst.trans ey.dst.symm),ex.src.trans (src.trans ey.src.symm)⟩
  exact Crypto.BlsFp2Neg.RISCV64.public_trace (neg_boundary ex cx) (neg_boundary ey cy) pub

private theorem selected_x_pc {base : Addr} {c : Invocation base} {s : CPU}
    (e : BeforeSelect c false s) : (selectedCPU false s).pc = base+118#64 := by
  have selected := (select_stage e).2.1
  exact selected.pc.trans (by rw [if_pos rfl,(select_entry e).pc,BitVec.add_assoc]; rfl)

attribute [local irreducible] affineCPU scaleCPU selectedCPU negInput negOutput normalizedInput normalizedCPU in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 4000000 in
theorem full_trace_public {base : Addr} {c d : Invocation base} {a b u v : CPU}
    (l : AffineResult (affineCall c) a) (r : AffineResult (affineCall d) b)
    (x : Outer c a u) (y : Outer d b v) (same : SamePublic c.cpu d.cpu)
    (affineEvents : List (List Access)) :
    fullTrace c.cpu a u affineEvents = fullTrace d.cpu b v affineEvents := by
  have an : a.pc = b.pc :=
    l.returns.trans ((affine_entry c).link.trans ((affine_entry d).link.symm.trans r.returns.symm))
  have scale := scale_trace_public an
  have scaled := scale_same x.scaleEntry y.scaleEntry l r same
  have xs := selected_trace_public false (x.chooseX.pc.trans y.chooseX.pc.symm)
    (x.chooseX.point.trans (same.2.2.1.trans y.chooseX.point.symm))
  have neg := negate_trace_public ((selected_x_pc x.chooseX).trans (selected_x_pc y.chooseX).symm)
  have negated := negate_same l r x y same
  have ys := selected_trace_public true (x.chooseY.pc.trans y.chooseY.pc.symm)
    (x.chooseY.point.trans (same.2.2.1.trans y.chooseY.point.symm))
  have normal := normalization_trace_public x.beforeNormal y.beforeNormal same
  have leave := leave_public (x.normalTail.pc.trans y.normalTail.pc.symm)
    (x.normalTail.stack.trans ((congrArg (· - 304#64) same.2.1).trans y.normalTail.stack.symm))
  rw [fullTrace,fullTrace,affine_setup_same same,scale,scaled,xs,neg,negated,ys,normal,leave]

end Crypto.BlsPsi2.RISCV64
