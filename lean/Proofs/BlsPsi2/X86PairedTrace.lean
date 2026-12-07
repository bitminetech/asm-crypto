import Proofs.BlsPsi2.X86Public
import Proofs.BlsFp2MulFp.X86Trace
import Proofs.BlsFp2Neg.X86Trace

namespace Crypto.BlsPsi2.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)

private theorem normalization_public {base : Val} {c d : Invocation base} {s t : Cpu}
    (a : BeforeNormal c s) (b : BeforeNormal d t) (p : NormalEnd c s) (q : NormalEnd d t)
    (point : c.cpu.regs.get .rdi = d.cpu.regs.get .rdi) : normalTailTrace s = normalTailTrace t := by
  have pc := a.pc.trans b.pc.symm
  have pt := a.point.trans (point.trans b.point.symm)
  have aFacts := normal_arguments s a.live
  have bFacts := normal_arguments t b.live
  have first : quiet normalizeArgs := by
    intro i seen u
    simp only [normalizeArgs,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl <;> rfl
  have normal := quiet_public _ (by decide +kernel) first aFacts.1.live bFacts.1.live pc
  have np := aFacts.1.pc.trans ((congrArg (·+14#64) pc).trans bFacts.1.pc.symm)
  have nd := aFacts.2.2.trans ((congrArg (·+192#64) pt).trans bFacts.2.2.symm)
  have ns := aFacts.2.1.trans ((congrArg (·+40491#64) pc).trans bFacts.2.1.symm)
  have second : quiet zeroArgs := by
    intro i seen u
    simp only [zeroArgs,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl <;> rfl
  have zero := quiet_public _ (by decide +kernel) second (clear_arguments _ p.lowLive).1.live
    (clear_arguments _ q.lowLive).1.live (p.lowPC.trans q.lowPC.symm)
  have zp := p.clearPC.trans q.clearPC.symm
  have zd : (clearStart (maskedOne s)).regs.get .rcx = (clearStart (maskedOne t)).regs.get .rcx := by
    rw [p.clearDst,q.clearDst]
    exact congrArg (·+240#64) point
  have clear : localTrace [clearLo .rax] (zeroed s) = localTrace [clearLo .rax] (zeroed t) := by
    change [((zeroed s).rip,clearLo .rax,[])] = [((zeroed t).rip,clearLo .rax,[])]
    rw [p.zeroedPC,q.zeroedPC]
  rw [normalTailTrace,normalTailTrace,normal,np,nd,ns,zero,zp,zd,clear]

private theorem scale_same {base : Val} {c d : Invocation base} {a b : Cpu}
    {l : AffineResult (affineCall c) a} {r : AffineResult (affineCall d) b}
    {left right : List Event} {xroute yroute}
    (x : Outer c a l left xroute) (y : Outer d b r right yroute) (same : SamePublic c.cpu d.cpu) :
    left = right := by
  let e := x.scaleEntry
  let f := y.scaleEntry
  have stack : (callSlot c.cpu).base = (callSlot d.cpu).base := by rw [callSlot_start,callSlot_start,same.2.1]
  have src : (scratch c.cpu).base = (scratch d.cpu).base := by
    rw [scratch_shape,scratch_shape]
    exact congrArg (·-248#64) same.2.1
  have dst : (temporary (pointArea c.cpu).base).base = (temporary (pointArea d.cpu).base).base :=
    congrArg (·+192#64) same.2.2.1
  have pub : Crypto.BlsFp2MulFp.X86_64.SamePublic (scaleCall l).cpu (scaleCall r).cpu :=
    ⟨e.pc.trans f.pc.symm,e.rsp.trans (stack.trans f.rsp.symm),e.destination.trans (dst.trans f.destination.symm),
      e.source.trans (src.trans f.source.symm),e.scalar.trans f.scalar.symm,e.link.trans f.link.symm⟩
  exact Crypto.BlsFp2MulFp.X86_64.public_trace (scaleCall l) (scaleCall r) pub x.scaleTrace y.scaleTrace

attribute [local irreducible] affineCPU scaleCPU scaledCPU selectedCPU negInput in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 3000000 in
private theorem negate_same {base : Val} {c d : Invocation base} {a b : Cpu}
    {l : AffineResult (affineCall c) a} {r : AffineResult (affineCall d) b}
    {left right : List Event} {xroute yroute}
    (x : Outer c a l left xroute) (y : Outer d b r right yroute) (same : SamePublic c.cpu d.cpu) :
    xroute.events = yroute.events := by
  let e := x.negEntry
  let f := y.negEntry
  have xv : NegValues c (negInput base (scaledCPU base a)) := by
    rw [negInput]
    exact neg_values l x.scale x.scaled
  have yv : NegValues d (negInput base (scaledCPU base b)) := by
    rw [negInput]
    exact neg_values r y.scale y.scaled
  have stack : (callSlot c.cpu).base = (callSlot d.cpu).base := by rw [callSlot_start,callSlot_start,same.2.1]
  have src : (affineArea (scratch c.cpu).base 1).base = (affineArea (scratch d.cpu).base 1).base := by
    rw [scratch_shape,scratch_shape]
    exact congrArg (fun sp => (affineArea (sp-248#64) 1).base) same.2.1
  have dst : (temporary (pointArea c.cpu).base).base = (temporary (pointArea d.cpu).base).base :=
    congrArg (·+192#64) same.2.2.1
  have pub : Crypto.BlsFp2Neg.X86_64.SamePublic (negInput base (scaledCPU base a)) (negInput base (scaledCPU base b)) := by
    refine ⟨e.pc.trans f.pc.symm,e.stack.trans (stack.trans f.stack.symm),?_,?_,?_⟩
    · change (negInput base (scaledCPU base a)).regs.get .rdi = (negInput base (scaledCPU base b)).regs.get .rdi
      exact e.dst.trans (dst.trans f.dst.symm)
    · change (negInput base (scaledCPU base a)).regs.get .rsi = (negInput base (scaledCPU base b)).regs.get .rsi
      exact e.src.trans (src.trans f.src.symm)
    · exact e.link.trans f.link.symm
  exact Crypto.BlsFp2Neg.X86_64.public_trace x.neg.detail y.neg.detail
    (neg_boundary e xv.source xv.pool) (neg_boundary f yv.source yv.pool) pub

def fullTrace (base : Val) (original affine : Cpu) (affineEvents scaleEvents negEvents : List Event) :=
  let scaled := scaledCPU base affine
  affineTrace original ++ affineEvents ++ (scaleTrace affine ++ scaleEvents) ++
    (selectedTrace false scaled ++ negateTrace (selectedCPU false scaled) ++ negEvents) ++
    (selectedTrace true (negOutput base scaled) ++ normalTailTrace (normalInput base scaled) ++
      localTrace leave (returnedInput base affine))

private theorem select_x_pc {base : Val} {c : Invocation base} {s : Cpu} (o : BeforeSelect c false s) :
    (selectedCPU false s).rip = base+206#64 := by
  exact (select_stage o).2.pc.trans (by rw [if_pos rfl,(select_entry o).pc,BitVec.add_assoc]; rfl)

theorem full_trace_public {base : Val} {c d : Invocation base} {a b : Cpu}
    {l : AffineResult (affineCall c) a} {r : AffineResult (affineCall d) b}
    {left right : List Event} {xroute yroute}
    (x : Outer c a l left xroute) (y : Outer d b r right yroute) (same : SamePublic c.cpu d.cpu)
    (affineEvents : List Event) :
    fullTrace base c.cpu a affineEvents left xroute.events = fullTrace base d.cpu b affineEvents right yroute.events := by
  have lc := affine_returned l
  have rc := affine_returned r
  have call := scale_trace_public lc.live rc.live (lc.pc.trans rc.pc.symm)
    (lc.sp.trans ((congrArg (·-248#64) same.2.1).trans rc.sp.symm))
  have scale := scale_same x y same
  have xs := selected_trace_public false x.chooseX.live y.chooseX.live (x.chooseX.pc.trans y.chooseX.pc.symm)
    (x.chooseX.point.trans (same.2.2.1.trans y.chooseX.point.symm))
  have xx := (select_stage x.chooseX).2
  have yy := (select_stage y.chooseX).2
  have nt := negate_trace_public xx.live yy.live ((select_x_pc x.chooseX).trans (select_x_pc y.chooseX).symm)
    (xx.stack.trans ((select_entry x.chooseX).stack.trans
      ((congrArg (·-248#64) same.2.1).trans ((select_entry y.chooseX).stack.symm.trans yy.stack.symm))))
  have neg := negate_same x y same
  have ys := selected_trace_public true x.chooseY.live y.chooseY.live (x.chooseY.pc.trans y.chooseY.pc.symm)
    (x.chooseY.point.trans (same.2.2.1.trans y.chooseY.point.symm))
  have n := normalization_public x.ready y.ready x.normal y.normal same.2.2.1
  have tail : localTrace leave (returnedInput base a) = localTrace leave (returnedInput base b) :=
    leave_public (x.normal.pc.trans y.normal.pc.symm)
      (x.normal.sp.trans ((congrArg (·-248#64) same.2.1).trans y.normal.sp.symm)) x.normal.live y.normal.live
  rw [fullTrace,fullTrace,affine_trace_public same c.live d.live,call,scale,xs,nt,neg,ys,n,tail]

end Crypto.BlsPsi2.X86_64
