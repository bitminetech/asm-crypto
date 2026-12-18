import Proofs.BlsMillerAdd.X86Parent

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1250000
namespace Crypto.BlsMillerAdd.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.BlsMiller (Layout Inputs Walk saves owned)
open Crypto.BlsMiller.X86_64 (Path Context sumAnchor)
open Crypto.BlsG2Double (pointValue)

variable [FeatureProfile]
structure Record (start : Cpu) (auth : Authority) (l : Layout) (s : Cpu) (es : Trace) : Prop where
  phases : ∃ mid child front tail,
    Walk (machine start auth l 728) lineSites 32 s front mid ∧ Ready start auth l 728 mid 297 ∧
    SumSite start auth l 728 child ∧ (setupEvents mid).length = setupCount ∧ LinkedSum.Route child tail ∧ es = front ++ setupEvents mid ++ tail

structure Body (start : Cpu) (auth : Authority) (s : Cpu) (es : Trace) (out : Cpu) : Prop where
  path : Path true start auth s es out
  record : Record start auth (locations start) s es
  ctx : Context true start auth (locations start) 728 out
  pc : out.rip = start.rip + 489#64
  sp : out.regs.get .rsp = (locations start).work
  live : out.ms = none
  saved : ∀ p, (saves (locations start) 728 48).Contains p → (byteView out.mem).cells p = (byteView s.mem).cells p
  outside : ∀ p, ¬owned (locations start) 728 p →
    (byteView out.mem).cells p = (byteView s.mem).cells p
  outputs : pointValue (byteView out.mem) (locations start).line = (result (locations start) (byteView s.mem)).line ∧
    pointValue (byteView out.mem) (locations start).t = (result (locations start) (byteView s.mem)).point

variable {auth otherAuth : Authority} {l : Layout} {start other s t : Cpu} {es fs : Trace}

theorem body (entry : Ready start auth (locations start) 728 s 32) (h : Inputs (locations start) (byteView s.mem)) :
    ∃ es out, Body start auth s es out := by
  obtain ⟨mid,child,front,a⟩ := handoff (start := start) entry h
  obtain ⟨out,tail,b⟩ := a.site.run (Nat.le_refl 1984) a.effects h a.staged
  have w := sequence_of a.walk
  have sp : out.regs.get .rsp = (locations start).work := by
    rw [b.abi.stack,a.site.sp,BitVec.sub_add_cancel]
  refine ⟨_,out,(w.path.append a.path).append b.path,⟨mid,child,front,tail,a.walk,a.ready,a.site,
    a.count,b.route,rfl⟩,a.context b,b.abi.pc.trans a.site.link,sp,b.abi.live,a.saved b,?_,a.outputs b h⟩
  intro p no
  have space := a.site.ctx.bounds.space
  have spill : ¬(locations start).spill.Contains p :=
    fun hit => no (.inr (.inr (space.toGeometry.spill_inside space.toExtents p hit)))
  refine (a.outside b p spill (fun hit => no (.inl hit)) ?_).trans
    (a.effects.outside space.valid p spill (fun _ w hit => no (space.owned_bank w p hit)))
  exact fun hit => no (.inr (.inr (space.toGeometry.work_inside space.toExtents p hit)))

def bodyCount := lengthOf lineSites + setupCount + BlsG2Add.X86_64.traceBound

theorem Record.count (a : Record start auth l s es) : es.length = bodyCount := by
  obtain ⟨_,_,_,_,w,_,_,len,sum,rfl⟩ := a.phases
  rw [List.length_append,List.length_append,(sequence_of w).count,len,sum.count,bodyCount]

theorem SumSite.public (pc : start.rip = other.rip)
    (a : SumSite start auth l 728 s) (b : SumSite other otherAuth l 728 t) :
    BlsG2Add.X86_64.SamePublic s t := by
  refine ⟨?_,a.sp.trans b.sp.symm,a.first.trans b.first.symm,a.second.trans b.second.symm,
    a.dst.trans b.dst.symm,?_⟩
  · simp only [a.pc,b.pc,sumAnchor,pc]
  · change s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)
    rw [a.link,b.link,pc]

theorem Record.public (a : Record start auth l s es) (b : Record other otherAuth l t fs)
    (pc : start.rip = other.rip) : es = fs := by
  obtain ⟨_,_,_,_,w,m,x,_,u,rfl⟩ := a.phases
  obtain ⟨_,_,_,_,v,n,y,_,z,rfl⟩ := b.phases
  exact congrArg₂ List.append
    (congrArg₂ List.append (walk_public pc w v) (setup_public pc m n))
    (u.public z (x.public pc y))

#print axioms body
#print axioms Record.count
#print axioms SumSite.public
#print axioms Record.public

end Crypto.BlsMillerAdd.X86_64
