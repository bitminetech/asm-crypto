import Proofs.BlsMillerAdd.RISCVChild
import Proofs.BlsMillerAdd.RISCVBounds
import Proofs.BlsMillerAdd.RISCVOriginal

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 950000
namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsMiller (Layout Inputs PlanExecution Walk saves)
open Crypto.BlsMiller.RISCV64 (Context Path lift_sum sumAnchor)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsG2Double (readPoint pointValue)

variable {start s mid child out : CPU} {front tail : Trace}

structure Handoff (start s mid child : CPU) (front : Trace) : Prop where
  walk : Walk (machine start (locations start) 720) lineSites 38 s front mid
  ready : Ready start (locations start) 720 mid 216
  effects : PlanExecution (locations start) stages s.mem mid.mem
  site : SumSite start (locations start) 720 child
  path : Path true start mid (stageEvents mid) child
  staged : Staged (locations start) mid.mem child.mem
  frame : ∀ p, ¬((locations start).bank .work).Contains p → child.mem.cells p = mid.mem.cells p
  retained : ∀ i : Fin 13, i.val ≠ 0 →
    child.reg (frameSlot i.val).register = mid.reg (frameSlot i.val).register
  platform : child.reg 3 = mid.reg 3 ∧ child.reg 4 = mid.reg 4

theorem handoff (entry : Ready start (locations start) 720 s 38) (h : Inputs (locations start) s.mem) :
    ∃ mid child front, Handoff start s mid child front := by
  have v := entry.ctx.bounds.space.valid
  obtain ⟨mid,front,w,done,steps,_,_,_⟩ := run_line (m := machine start (locations start) 720)
    (cpu := s) (plan := lineSites) (start := 38) (stop := 216) rfl v
    (single start _ _) h entry line_checked line_plan_exact
  change Ready start (locations start) 720 mid 216 at done
  obtain ⟨st,_,_,frame⟩ := sum_prepared (base := start.pc) (entry := start) v done.pointers
    done.pc (z_ready done).pool
  exact ⟨mid,sumEntry (stagedState mid),front,w,done,steps,stage_site done,stage_path done,st,frame,
    stage_saved mid,(stage_reg mid 3 (by decide)),(stage_reg mid 4 (by decide))⟩

theorem Handoff.run (a : Handoff start s mid child front)
    (ctx : Context true start (locations start) 720 start)
    {es : Trace} (cap : Path true start start es s) (h : Inputs (locations start) s.mem)
    (suffix : Suffix (sumAnchor start).pc start.mem) :
    ∃ out tail, LinkedSum.Result child out tail := by
  have before := (cap.append (sequence_of a.walk).path).append a.path
  have fixed := (before.frame ctx.authority).2
  exact a.site.run a.effects h a.staged (a.site.suffix fixed suffix)

theorem Handoff.outside (a : Handoff start s mid child front)
    (sum : LinkedSum.Result child out tail) (p : Addr)
    (spill : ¬(locations start).spill.Contains p)
    (state : ¬((locations start).bank .state).Contains p)
    (work : ¬((locations start).bank .work).Contains p) :
    out.mem.cells p = mid.mem.cells p := by
  refine (sum.frame p ?_).trans (a.frame p work)
  intro hit
  rcases hit with point | stack
  · rw [a.site.dest] at point
    exact state point
  · change (BlsG2Add.RISCV64.stack child).Contains p at stack
    rw [a.site.stack] at stack
    exact spill stack

theorem Handoff.saved (a : Handoff start s mid child front)
    (sum : LinkedSum.Result child out tail) (p : Addr)
    (hit : (saves (locations start) 720 48).Contains p) : out.mem.cells p = s.mem.cells p := by
  have e := a.site.ctx.bounds.space.toExtents
  have part := partition start
  exact (a.outside sum p (fun h => part.child e p ⟨h,hit⟩)
    (fun h => part.bank e .state p ⟨h,hit⟩) (fun h => part.bank e .work p ⟨h,hit⟩)).trans
    (a.effects.keeps_saves part e p hit)

theorem Handoff.outputs (a : Handoff start s mid child front)
    (sum : LinkedSum.Result child out tail) (h : Inputs (locations start) s.mem) :
    pointValue out.mem (locations start).line = (result (locations start) s.mem).line ∧
    pointValue out.mem (locations start).t = (result (locations start) s.mem).point := by
  have v := a.site.ctx.bounds.space.valid
  apply written_result v rfl h a.effects a.staged
  · intro p hit
    exact a.outside sum p (fun q => v.spill .line p ⟨q,hit⟩)
      (fun q => v.disjoint .state .line (by decide) p ⟨q,hit⟩)
      (fun q => v.disjoint .work .line (by decide) p ⟨q,hit⟩)
  · have value := sum.value
    simp only [BlsG2Add.RISCV64.initialPoint,BlsG2Add.source,Bool.false_eq_true,
      if_false,if_true,a.site.first,a.site.second,a.site.dst] at value
    exact value

#print axioms handoff
#print axioms Handoff.run
#print axioms Handoff.outside
#print axioms Handoff.saved
#print axioms Handoff.outputs

end Crypto.BlsMillerAdd.RISCV64
