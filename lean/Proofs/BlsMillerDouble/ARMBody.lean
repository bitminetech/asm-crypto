import Proofs.BlsMillerDouble.ARMZPath

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 1400000
namespace Crypto.BlsMillerDouble.ARM64

open Crypto.BlsMiller (Layout Walk Inputs PlanExecution Partition saves owned)
open Crypto.BlsMiller.ARM64 (Path Trace)
open Crypto.BlsG2Double (pointValue)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform)
open Crypto.AES128CTR.ARM64 (RegisterFrame)
open Crypto.Poly1305 (Word)
open Arm64 (State)

inductive TailTrace (start : Word) (l : Layout) (own : Nat) (mid : State) : Bool → Trace → Prop
  | skip : TailTrace start l own mid true []
  | finite {work : State} {events : Trace}
      (walk : Walk (machine start l own) remainingSites 360 (routed mid) events work)
      (ready : Ready start l own work 588) :
      TailTrace start l own mid false (events ++ zEvents work)

structure Record (start : Word) (l : Layout) (own : Nat) (s : State) (flag : Bool)
    (events : Trace) : Prop where
  phases : ∃ mid front tail,
    Walk (machine start l own) firstSites 48 s front mid ∧ Ready start l own mid 272 ∧
    (routed mid).pc = start + (if flag then 644#64 else 360#64) ∧
    TailTrace start l own mid flag tail ∧ events = front ++ scanEvents mid ++ tail

structure Body (start : Word) (l : Layout) (own : Nat) (s : State) (events : Trace) (out : State) : Prop where
  path : Path false start s events out
  record : Record start l own s (infinity l s.mem) events
  effects : ∃ m, PlanExecution l (stages (infinity l s.mem)) s.mem m ∧ Finish l (infinity l s.mem) m out.mem
  pc : out.pc = start + 644#64
  sp : out.sp = l.work
  live : out.status = .Running
  frame : RegisterFrame keepPlatform s out

variable {l : Layout} {own : Nat} {start : Word} {s out : State} {es : Trace}

structure Scanned (start : Word) (l : Layout) (own : Nat) (s mid : State) (front : Trace)
    (slots : Crypto.BlsMiller.Slot → Option Crypto.BlsG2Double.Pair) : Prop where
  walk : Walk (machine start l own) firstSites 48 s front mid
  ready : Ready start l own mid 272
  step : Midway (machine start l own) s mid slots
  route : (routed mid).pc = start + (if infinity l s.mem then 644#64 else 360#64)
  mem : (routed mid).mem = mid.mem

theorem scan_body (entry : Ready start l own s 48) (h : Inputs l s.mem) :
    ∃ mid front slots, Scanned start l own s mid front slots := by
  have valid := entry.ctx.bounds.space.valid
  have dbl := entry.ctx.bounds.kind
  obtain ⟨mid,front,slots,w,ready,step,_⟩ :=
    run_first (m := machine start l own) (cpu := s) (plan := firstSites)
      (start := 48) (stop := 272) dbl valid (single start l own) h entry first_checked first_plan_exact
  change Ready start l own mid 272 at ready
  have z := step.effects.untouched valid (k := .z) (by change 192 + 96 ≤ 288; decide) (by decide +kernel)
  have r : (routed mid).pc = start + (if infinity l s.mem then 644#64 else 360#64) ∧
    (routed mid).mem = mid.mem := by
    rw [routed_eq]
    exact route mid (zero_reads ready.ctx.memory ready.pointers) ready.pointers h z (base := start) ready.pc
  exact ⟨mid,front,slots,w,ready,step,r.1,r.2⟩

variable {mid : State} {front : Trace}
  {slots : Crypto.BlsMiller.Slot → Option Crypto.BlsG2Double.Pair}

theorem resume_body {resume : State} (step : Midway (machine start l own) s mid slots)
    (h : Inputs l s.mem) (flag : infinity l s.mem = false) (mem : resume.mem = mid.mem)
    (next : Ready start l own resume 360) :
    ∃ work tail, Walk (machine start l own) remainingSites 360 resume tail work ∧
      Ready start l own work 588 ∧ PlanExecution l (stages (infinity l s.mem)) s.mem work.mem :=
  run_remaining (plan := remainingSites) (start := 360) (stop := 588) (resume := resume)
    step next.ctx.bounds.kind next.ctx.bounds.space.valid (single start l own) h flag mem next
    remaining_checked remaining_plan_exact

theorem finish_body (entry : Ready start l own s 48) (h : Inputs l s.mem)
    (scan : Scanned start l own s mid front slots) :
    ∃ es out, Body start l own s es out := by
  obtain ⟨w,ready,step,pc,mem⟩ := scan
  have a := sequence_of w
  have routePath := scan_path ready
  have p := scan_pointers ready
  have valid := entry.ctx.bounds.space.valid
  have dbl := entry.ctx.bounds.kind
  have frame := a.frame.trans (scan_frame mid)
  have live := (scan_sp ready).2
  cases flag : infinity l s.mem with
  | true =>
    refine ⟨front ++ scanEvents mid ++ [],routed mid,(a.path.append routePath).append (.nil _ live),
      ⟨mid,front,[],w,ready,pc,?_,rfl⟩,⟨mid.mem,?_,?_⟩,?_,p.sp,live,frame⟩
    · rw [flag]
      exact .skip
    · rw [flag]
      exact step.effects
    · rw [flag]
      exact ⟨fun _ => mem,by simp,fun q _ => congrArg (fun m : Arm64.Memory => m.cells q) mem⟩
    · rw [pc,flag]
      rfl
  | false =>
    have next : Ready start l own (routed mid) 360 :=
      ⟨ready.ctx.advance routePath (fun q _ => by rw [mem]),p,by rw [pc,flag]; rfl,live⟩
    obtain ⟨work,tail,walk,done,steps⟩ :=
      resume_body (resume := routed mid) step h flag mem next
    change Ready start l own work 588 at done
    have b := sequence_of walk
    obtain ⟨finish,exit,stack,running⟩ := finite_finish done.ctx.memory done.pointers dbl
    refine ⟨front ++ scanEvents mid ++ (tail ++ zEvents work),copiedZ work,
      (a.path.append routePath).append (b.path.append (z_path done)),
      ⟨mid,front,tail ++ zEvents work,w,ready,pc,?_,rfl⟩,⟨work.mem,steps,?_⟩,?_,
      stack.trans done.pointers.sp,running.trans done.live,(frame.trans b.frame).trans (z_frame work)⟩
    · rw [flag]
      exact .finite walk done
    · rw [flag]
      exact finish
    · rw [copiedZ,exit,done.pc,BitVec.add_assoc]
      rfl

theorem body (entry : Ready start l own s 48) (h : Inputs l s.mem) :
    ∃ es out, Body start l own s es out := by
  obtain ⟨_,_,_,scan⟩ := scan_body entry h
  exact finish_body entry h scan

theorem Body.outputs (run : Body start l own s es out)
    (entry : Ready start l own s 48) (h : Inputs l s.mem) :
    pointValue out.mem l.line = (result l s.mem).line ∧
    pointValue out.mem l.t = (result l s.mem).point := by
  obtain ⟨_,steps,finish⟩ := run.effects
  exact written_result entry.ctx.bounds.space.valid entry.ctx.bounds.kind h steps finish

theorem Body.saved {size : Nat} (run : Body start l own s es out)
    (entry : Ready start l own s 48) (part : Partition l own size)
    (p : Word) (hit : (saves l own size).Contains p) :
    out.mem.cells p = s.mem.cells p := by
  obtain ⟨_,steps,finish⟩ := run.effects
  have space := entry.ctx.bounds.space
  refine (finish.frame p ?_).trans (steps.keeps_saves part space.toExtents p hit)
  intro inside
  exact part.bank space.toExtents .state p
    ⟨Layout.inside space.valid (k := .z) (by change 192 + 96 ≤ 288; decide) p inside,hit⟩


theorem Body.outside (run : Body start l own s es out)
    (entry : Ready start l own s 48) (p : Word) (no : ¬owned l own p) :
    out.mem.cells p = s.mem.cells p := by
  obtain ⟨_,steps,finish⟩ := run.effects
  have space := entry.ctx.bounds.space
  refine (finish.frame p ?_).trans (steps.outside space.valid p ?_ ?_)
  · exact fun hit => no (space.owned_slot (k := .z) (by change 192 + 96 ≤ 288; decide)
      (by decide) p hit)
  · exact fun hit => no (.inr (.inr (space.toGeometry.spill_inside space.toExtents p hit)))
  · exact fun _ w hit => no (space.owned_bank w p hit)

#print axioms scan_body
#print axioms resume_body
#print axioms finish_body
#print axioms body
#print axioms Body.outputs
#print axioms Body.saved
#print axioms Body.outside

end Crypto.BlsMillerDouble.ARM64
