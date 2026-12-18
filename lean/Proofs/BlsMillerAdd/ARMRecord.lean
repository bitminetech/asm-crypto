import Proofs.BlsMillerAdd.ARMParent

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1250000
namespace Crypto.BlsMillerAdd.ARM64

open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.BlsMiller (Layout Inputs Walk saves)
open Crypto.BlsMiller.ARM64 (Path Trace Context sumAnchor)
open Crypto.BlsG2Double (pointValue)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

structure Record (base : Word) (l : Layout) (s : State) (es : Trace) : Prop where
  phases : ∃ mid child front tail,
    Walk (machine base l 768) lineSites 52 s front mid ∧ Ready base l 768 mid 252 ∧
    SumSite base l 768 child ∧ LinkedSum.Route (sumAnchor base) child tail ∧ es = front ++ setupEvents mid ++ tail

structure Body (base : Word) (start s : State) (es : Trace) (out : State) : Prop where
  path : Path true base s es out
  record : Record base (locations start) s es
  ctx : Context true base (locations start) 768 out
  pc : out.pc = base + 376#64
  sp : out.sp = (locations start).work
  live : out.status = .Running
  frame : RegisterFrame platform s out
  saved : ∀ p, (saves (locations start) 768 96).Contains p → out.mem.cells p = s.mem.cells p
  outputs : pointValue out.mem (locations start).line = (result (locations start) s.mem).line ∧
    pointValue out.mem (locations start).t = (result (locations start) s.mem).point

variable {base : Word} {l : Layout} {start s t : State} {es fs : Trace}

theorem body (entry : Ready base (locations start) 768 s 52) (h : Inputs (locations start) s.mem) :
    ∃ es out, Body base start s es out := by
  obtain ⟨mid,child,front,a⟩ := handoff (start := start) entry h
  obtain ⟨out,tail,b⟩ := a.site.run a.effects h a.staged
  have w := sequence_of a.walk
  have f : RegisterFrame platform s mid :=
    ⟨fun i h => w.frame.regs i (by simp [BlsFp6Mul.ARM64.keepPlatform,beq_iff_eq.mp h]),
      w.frame.vectors,w.frame.fpsr,w.frame.threadPointer⟩
  exact ⟨_,out,(w.path.append a.path).append b.path,⟨mid,child,front,tail,a.walk,a.ready,a.site,b.route,rfl⟩,
    a.context b,b.abi.returns.trans a.site.link,b.abi.stack.trans a.site.sp,b.abi.live,
    (f.trans a.platformKept).trans b.registers,a.saved b,a.outputs b h⟩

def bodyCount := lengthOf lineSites + setupCount + BlsG2Add.ARM64.stepsBound

theorem Record.count (a : Record base l s es) : es.length = bodyCount := by
  obtain ⟨_,_,_,_,w,_,_,sum,rfl⟩ := a.phases
  rw [List.length_append,List.length_append,(sequence_of w).count,setup_length,sum.count,bodyCount]

theorem SumSite.public (a : SumSite base l 768 s) (b : SumSite base l 768 t) :
    BlsG2Add.ARM64.SamePublic s t :=
  ⟨a.first.trans b.first.symm,a.second.trans b.second.symm,a.dst.trans b.dst.symm,
    a.sp.trans b.sp.symm,a.link.trans b.link.symm⟩

theorem Record.public (a : Record base l s es) (b : Record base l t fs) : es = fs := by
  obtain ⟨_,_,_,_,w,m,x,u,rfl⟩ := a.phases
  obtain ⟨_,_,_,_,v,n,y,z,rfl⟩ := b.phases
  exact congrArg₂ List.append
    (congrArg₂ List.append (walk_public w v) (setup_public m n))
    (u.public z (x.public y))

#print axioms body
#print axioms Record.count
#print axioms SumSite.public
#print axioms Record.public

end Crypto.BlsMillerAdd.ARM64
