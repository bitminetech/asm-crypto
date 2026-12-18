import Proofs.BlsMillerAdd.ARMChild
import Proofs.BlsMillerAdd.Segments

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1250000
namespace Crypto.BlsMillerAdd.ARM64

open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.BlsMiller (Layout Inputs PlanExecution Walk saves owned)
open Crypto.BlsMiller.ARM64 (Path Trace Context)
open Crypto.BlsG2Double (pointValue)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

variable {base : Word} {start s mid child out : State} {front tail : Trace}

structure Handoff (base : Word) (start s mid child : State) (front : Trace) : Prop where
  walk : Walk (machine base (locations start) 768) lineSites 52 s front mid
  ready : Ready base (locations start) 768 mid 252
  effects : PlanExecution (locations start) stages s.mem mid.mem
  site : SumSite base (locations start) 768 child
  path : Path true base mid (setupEvents mid) child
  staged : Staged (locations start) mid.mem child.mem
  frame : ∀ p, ¬((locations start).bank .work).Contains p → child.mem.cells p = mid.mem.cells p
  platformKept : RegisterFrame platform mid child

theorem handoff (entry : Ready base (locations start) 768 s 52) (h : Inputs (locations start) s.mem) :
    ∃ mid child front, Handoff base start s mid child front := by
  have v := entry.ctx.bounds.space.valid
  obtain ⟨mid,front,w,done,steps,_,_,_⟩ := run_line (m := machine base (locations start) 768)
    (cpu := s) (plan := lineSites) (start := 52) (stop := 252) rfl v
    (single base _ _) h entry line_checked line_plan_exact
  change Ready base (locations start) 768 mid 252 at done
  obtain ⟨path,f,site,staged,frame⟩ := stage_site (entry := start) done
  exact ⟨mid,sumEntry (stagedState mid),front,w,done,steps,site,path,staged,frame,f⟩

theorem Handoff.context (a : Handoff base start s mid child front)
    (sum : LinkedSum.Result base child out tail) :
    Context true base (locations start) 768 out := by
  apply a.site.ctx.advance sum.path
  intro p away
  apply sum.frame
  rintro (hit | hit)
  · rw [a.site.dest] at hit
    exact away (.inl hit)
  · exact away (.inr (.inr (a.site.stack_owned p hit)))

theorem Handoff.outside (a : Handoff base start s mid child front)
    (sum : LinkedSum.Result base child out tail) (p : Word)
    (spill : ¬(locations start).spill.Contains p)
    (state : ¬((locations start).bank .state).Contains p)
    (work : ¬((locations start).bank .work).Contains p) :
    out.mem.cells p = mid.mem.cells p := by
  refine (sum.frame p ?_).trans (a.frame p work)
  intro hit
  rcases hit with point | stack
  · rw [a.site.dest] at point
    exact state point
  · change (BlsG2Add.ARM64.stackRegion child).Contains p at stack
    rw [a.site.stack] at stack
    exact spill stack

theorem Handoff.saved (a : Handoff base start s mid child front)
    (sum : LinkedSum.Result base child out tail) (p : Word)
    (hit : (saves (locations start) 768 96).Contains p) : out.mem.cells p = s.mem.cells p := by
  have e := a.site.ctx.bounds.space.toExtents
  have part := partition start
  exact (a.outside sum p (fun h => part.child e p ⟨h,hit⟩)
    (fun h => part.bank e .state p ⟨h,hit⟩) (fun h => part.bank e .work p ⟨h,hit⟩)).trans
    (a.effects.keeps_saves part e p hit)

theorem Handoff.outputs (a : Handoff base start s mid child front)
    (sum : LinkedSum.Result base child out tail) (h : Inputs (locations start) s.mem) :
    pointValue out.mem (locations start).line = (result (locations start) s.mem).line ∧
    pointValue out.mem (locations start).t = (result (locations start) s.mem).point := by
  have v := a.site.ctx.bounds.space.valid
  apply written_result v rfl h a.effects a.staged
  · intro p hit
    exact a.outside sum p (fun q => v.spill .line p ⟨q,hit⟩)
      (fun q => v.disjoint .state .line (by decide) p ⟨q,hit⟩)
      (fun q => v.disjoint .work .line (by decide) p ⟨q,hit⟩)
  · have value := sum.value
    simp only [BlsG2Add.ARM64.initialPoint,BlsG2Add.source,Bool.false_eq_true,
      if_false,if_true,a.site.first,a.site.second,a.site.dst] at value
    exact value

#print axioms handoff
#print axioms Handoff.context
#print axioms Handoff.outside
#print axioms Handoff.saved
#print axioms Handoff.outputs

end Crypto.BlsMillerAdd.ARM64
