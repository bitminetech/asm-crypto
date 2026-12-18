import Proofs.BlsMillerAdd.X86ChildResources
import Proofs.BlsG2Add.X86Equal

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 2100000
namespace Crypto.BlsMillerAdd.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsG2Double (pointValue)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.BlsG2Add.X86_64 (Resources Invocation CallRoute SamePublic clip clip_subset native_call
  doubleAnchor initialPoint traceBound call_public route_count)
open Crypto.BlsMiller.X86_64 (Path sumAnchor)
open Crypto.BlsMiller (Inputs PlanExecution Layout)

variable [FeatureProfile] {start child x y s t out : Cpu} {auth : Authority} {es fs : List Event}

namespace LinkedSum

theorem double_shift (pc : x.rip = y.rip)
    (p : BlsG2Double.X86_64.Path x auth s es t) :
    BlsG2Double.X86_64.Path y auth s es t := by
  induction p with
  | nil => exact .nil _
  | localSegment front _ ih => rw [pc] at front; exact .localSegment front ih
  | multiply loc front _ ih =>
    exact .multiply (by simpa only [BlsG2Double.X86_64.anchor,pc] using loc) front ih
  | addition loc front _ ih =>
    exact .addition (by simpa only [BlsG2Double.X86_64.anchor,pc] using loc) front ih
  | subtract loc front _ ih =>
    exact .subtract (by simpa only [BlsG2Double.X86_64.anchor,pc] using loc) front ih
  | square loc front _ ih =>
    exact .square (by simpa only [BlsG2Double.X86_64.anchor,pc] using loc) front ih

theorem shift (pc : x.rip = y.rip)
    (p : BlsG2Add.X86_64.Path x auth s es t) : BlsG2Add.X86_64.Path y auth s es t := by
  induction p with
  | nil => exact .nil _
  | localSegment front _ ih => rw [pc] at front; exact .localSegment front ih
  | childSegment front _ ih =>
    have pos : (doubleAnchor x).rip = (doubleAnchor y).rip := by simp only [doubleAnchor,pc]
    exact .childSegment (double_shift pos front) ih

structure Route (s : Cpu) (es : List Event) : Prop where
  run : ∃ (c : Invocation s.rip) (u : Cpu), c.cpu = s ∧ CallRoute c u es

theorem Route.count (r : Route s es) : es.length = traceBound := by
  obtain ⟨_,_,_,h⟩ := r.run
  exact route_count h

theorem Route.public (r : Route s es) (q : Route t fs) (same : SamePublic s t) : es = fs := by
  obtain ⟨a,u,ha,ra⟩ := r.run
  have h : ∃ (b : Invocation s.rip) (v : Cpu), b.cpu = t ∧ CallRoute b v fs := by
    rw [same.pc]
    exact q.run
  obtain ⟨b,v,hb,rb⟩ := h
  exact call_public a b (by rw [ha,hb]; exact same) ra rb

structure Result (start : Cpu) (auth : Authority) (s out : Cpu) (es : List Event) : Prop where
  path : Path true start auth s es out
  abi : BlsG1Double.X86_64.Returned s out out
  status : out.regs.get .rax = 0#64
  value : pointValue (byteView out.mem) (BlsG2Add.X86_64.layout s).destination =
    BlsG2Add.reference (initialPoint s false) (initialPoint s true)
  frame : ∀ p, ¬(BlsG2Add.X86_64.scopeAt s.rip s).exclusive p →
    (byteView out.mem).cells p = (byteView s.mem).cells p
  route : Route s es

theorem physical {base : Val} (c : Resources base) (pc : c.cpu.rip = (sumAnchor start).rip) :
    ∃ out es, Result start c.authority c.cpu out es := by
  obtain ⟨out,es,p,route,res⟩ := native_call (clip c)
  have raw : BlsG2Add.X86_64.Path c.cpu c.authority c.cpu es out := p.weaken (clip_subset c)
  refine ⟨out,es,?_,res.caller,res.status,res.value,?_,?_⟩
  · simpa only [List.append_nil] using (Path.sum rfl (shift pc raw) (.nil out))
  · intro p away
    have kept := res.outside p (fun h => away (.inr h)) (fun h => away (.inl h))
    exact congrArg (fun x => some (none,x)) kept
  · constructor
    rw [c.pc]
    exact ⟨clip c,out,rfl,route⟩

end LinkedSum

theorem SumSite.run {l : Layout} {own : Nat} (a : SumSite start auth l own child)
    (room : 1976 + 8 ≤ l.spill.bytes) {m n : Arm64.Memory}
    (steps : PlanExecution l stages m n) (h : Inputs l m) (stage : Staged l n (byteView child.mem)) :
    ∃ out es, LinkedSum.Result start auth child out es :=
  LinkedSum.physical (a.resources room steps h stage) a.pc

#print axioms LinkedSum.double_shift
#print axioms LinkedSum.shift
#print axioms LinkedSum.Route.count
#print axioms LinkedSum.Route.public
#print axioms LinkedSum.physical
#print axioms SumSite.run

end Crypto.BlsMillerAdd.X86_64
