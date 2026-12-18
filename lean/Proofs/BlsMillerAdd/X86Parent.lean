import Proofs.BlsMillerAdd.X86Child
import Proofs.BlsMillerAdd.X86FrameTrace
import Proofs.BlsMillerAdd.Segments

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1250000
namespace Crypto.BlsMillerAdd.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.Poly1305 (Word)
open Crypto.BlsMiller (Layout Inputs PlanExecution Walk saves owned)
open Crypto.BlsMiller.X86_64 (Path Context)
open Crypto.BlsG2Double (pointValue)
variable [FeatureProfile]
abbrev Trace := List Event

variable {auth : Authority} {start s mid child out : Cpu} {front tail : Trace}

structure Handoff (auth : Authority) (start s mid child : Cpu) (front : Trace) : Prop where
  walk : Walk (machine start auth (locations start) 728) lineSites 32 s front mid
  ready : Ready start auth (locations start) 728 mid 297
  effects : PlanExecution (locations start) stages (byteView s.mem) (byteView mid.mem)
  site : SumSite start auth (locations start) 728 child
  path : Path true start auth mid (setupEvents mid) child
  staged : Staged (locations start) (byteView mid.mem) (byteView child.mem)
  frame : ∀ p, ¬(locations start).spill.Contains p → ¬((locations start).bank .work).Contains p → (byteView child.mem).cells p = (byteView mid.mem).cells p
  count : (setupEvents mid).length = setupCount

theorem handoff (entry : Ready start auth (locations start) 728 s 32) (h : Inputs (locations start) (byteView s.mem)) :
    ∃ mid child front, Handoff auth start s mid child front := by
  have v := entry.ctx.bounds.space.valid
  obtain ⟨mid,front,w,done,steps,_,_,_⟩ := run_line (m := machine start auth (locations start) 728)
    (cpu := s) (plan := lineSites) (start := 32) (stop := 297) rfl v
    (single start auth _ _) h entry line_certified line_plan_exact
  change Ready start auth (locations start) 728 mid 297 at done
  obtain ⟨path,site,staged,frame,f⟩ := stage_site done
  exact ⟨mid,childState mid,front,w,done,steps,site,path,staged,frame,f⟩

theorem Handoff.context (a : Handoff auth start s mid child front)
    (sum : LinkedSum.Result start auth child out tail) :
    Context true start auth (locations start) 728 out := by
  apply a.site.ctx.advance
  intro p away
  apply sum.frame
  rintro (hit | hit)
  · rw [a.site.dest] at hit
    exact away (.inl hit)
  · exact away (.inr (.inr (a.site.stack_owned (Nat.le_refl 1984) p hit)))

theorem Handoff.outside (a : Handoff auth start s mid child front)
    (sum : LinkedSum.Result start auth child out tail) (p : Word)
    (spill : ¬(locations start).spill.Contains p)
    (state : ¬((locations start).bank .state).Contains p)
    (work : ¬((locations start).bank .work).Contains p) :
    (byteView out.mem).cells p = (byteView mid.mem).cells p := by
  refine (sum.frame p ?_).trans (a.frame p spill work)
  intro hit
  rcases hit with point | stack
  · rw [a.site.dest] at point
    exact state point
  · change (BlsG2Add.X86_64.stackRegion child).Contains p at stack
    rw [a.site.stack] at stack
    exact spill (a.site.ctx.bounds.space.below_spill (Nat.le_refl 1984 : 1976 + 8 ≤ (locations start).spill.bytes) (by decide) p stack)

theorem Handoff.saved (a : Handoff auth start s mid child front)
    (sum : LinkedSum.Result start auth child out tail) (p : Word)
    (hit : (saves (locations start) 728 48).Contains p) : (byteView out.mem).cells p = (byteView s.mem).cells p := by
  have e := a.site.ctx.bounds.space.toExtents
  have part := partition start
  exact (a.outside sum p (fun h => part.child e p ⟨h,hit⟩)
    (fun h => part.bank e .state p ⟨h,hit⟩) (fun h => part.bank e .work p ⟨h,hit⟩)).trans
    (a.effects.keeps_saves part e p hit)

theorem Handoff.outputs (a : Handoff auth start s mid child front)
    (sum : LinkedSum.Result start auth child out tail) (h : Inputs (locations start) (byteView s.mem)) :
    pointValue (byteView out.mem) (locations start).line = (result (locations start) (byteView s.mem)).line ∧
    pointValue (byteView out.mem) (locations start).t = (result (locations start) (byteView s.mem)).point := by
  have v := a.site.ctx.bounds.space.valid
  apply written_result v rfl h a.effects a.staged
  · intro p hit
    exact a.outside sum p (fun q => v.spill .line p ⟨q,hit⟩)
      (fun q => v.disjoint .state .line (by decide) p ⟨q,hit⟩)
      (fun q => v.disjoint .work .line (by decide) p ⟨q,hit⟩)
  · have value := sum.value
    simp only [BlsG2Add.X86_64.initialPoint,BlsG2Add.source,Bool.false_eq_true,
      if_false,if_true,a.site.first,a.site.second,a.site.dst] at value
    exact value

#print axioms handoff
#print axioms Handoff.context
#print axioms Handoff.outside
#print axioms Handoff.saved
#print axioms Handoff.outputs

end Crypto.BlsMillerAdd.X86_64
