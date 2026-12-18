import Proofs.BlsMillerAdd.RISCVParent

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 950000
namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsMiller (Layout Inputs Walk saves)
open Crypto.BlsMiller.RISCV64 (Context Path lift_sum sumAnchor)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsG2Double (pointValue)

structure Record (start : CPU) (l : Layout) (s : CPU) (es : Trace) : Prop where
  phases : ∃ mid child front tail,
    Walk (machine start l 720) lineSites 38 s front mid ∧ Ready start l 720 mid 216 ∧
    SumSite start l 720 child ∧ LinkedSum.Route child tail ∧ es = front ++ stageEvents mid ++ tail

structure Body (start s : CPU) (es : Trace) (out : CPU) : Prop where
  path : Path true start s es out
  record : Record start (locations start) s es
  pc : out.pc = start.pc + 298#64
  sp : out.reg 2 = (locations start).work
  retained : ∀ i : Fin 13, i.val ≠ 0 →
    out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  platform : out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4
  saved : ∀ p, (saves (locations start) 720 48).Contains p → out.mem.cells p = s.mem.cells p
  outputs : pointValue out.mem (locations start).line = (result (locations start) s.mem).line ∧
    pointValue out.mem (locations start).t = (result (locations start) s.mem).point

variable {start other s t : CPU} {l : Layout} {es fs : Trace}

theorem body (ctx : Context true start (locations start) 720 start)
    (cap : Path true start start es s) (entry : Ready start (locations start) 720 s 38)
    (h : Inputs (locations start) s.mem) (suffix : Suffix (sumAnchor start).pc start.mem) :
    ∃ trace out, Body start s trace out := by
  obtain ⟨mid,child,front,a⟩ := handoff entry h
  obtain ⟨out,tail,b⟩ := a.run ctx cap h suffix
  have w := sequence_of a.walk
  exact ⟨front ++ stageEvents mid ++ tail,out,(w.path.append a.path).append (lift_sum rfl a.site.pc b.path),
    ⟨mid,child,front,tail,a.walk,a.ready,a.site,b.route,rfl⟩,
    b.abi.pc.trans a.site.link,b.abi.sp.trans a.site.sp,
    fun i nz => (b.abi.saved i).trans ((a.retained i nz).trans (w.retained i nz)),
    ⟨b.platform.1.trans (a.platform.1.trans w.platform.1),b.platform.2.trans (a.platform.2.trans w.platform.2)⟩,
    a.saved b,a.outputs b h⟩

def bodyCount := lengthOf lineSites + stageCount + BlsG2Add.RISCV64.traceBound

theorem Record.count (a : Record start l s es) : es.length = bodyCount := by
  obtain ⟨_,_,_,_,w,_,_,sum,rfl⟩ := a.phases
  rw [List.length_append,List.length_append,(sequence_of w).count,stage_length,sum.count,bodyCount]

theorem SumSite.public (a : SumSite start l 720 s) (b : SumSite other l 720 t)
    (pc : start.pc = other.pc) : BlsG2Add.RISCV64.SamePublic s t := by
  have here : (sumAnchor start).pc = (sumAnchor other).pc := by simp only [sumAnchor,pc]
  exact ⟨a.pc.trans (here.trans b.pc.symm),a.sp.trans b.sp.symm,
    a.first.trans b.first.symm,a.second.trans b.second.symm,a.dst.trans b.dst.symm,
    a.link.trans ((congrArg (fun p => p + 298#64) pc).trans b.link.symm)⟩

theorem Record.public (pc : start.pc = other.pc) (a : Record start l s es) (b : Record other l t fs) :
    es = fs := by
  obtain ⟨_,_,_,_,w,m,x,u,rfl⟩ := a.phases
  obtain ⟨_,_,_,_,v,n,y,z,rfl⟩ := b.phases
  exact congrArg₂ List.append
    (congrArg₂ List.append (walk_public pc w v) (stage_public m n pc))
    (u.public z (x.public y pc))

#print axioms body
#print axioms Record.count
#print axioms SumSite.public
#print axioms Record.public

end Crypto.BlsMillerAdd.RISCV64
