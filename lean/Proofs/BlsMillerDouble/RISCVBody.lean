import Proofs.BlsMillerDouble.RISCVScan
import Proofs.BlsMillerDouble.RISCVZPath
import Proofs.BlsMillerDouble.RISCVBounds
import Proofs.BlsMillerDouble.RISCVOriginal

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 480000
namespace Crypto.BlsMillerDouble.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.BlsMiller (Layout Walk Inputs PlanExecution Partition saves)
open Crypto.BlsMiller.RISCV64 (Path)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsG2Double (pointValue)

abbrev Trace := List (List Access)

inductive TailTrace (start : CPU) (l : Layout) (own : Nat) (mid : CPU) : Bool → Trace → Prop
  | skip : TailTrace start l own mid true []
  | finite {work : CPU} {events : Trace}
      (walk : Walk (machine start l own) remainingSites 268 (routed mid) events work)
      (ready : Ready start l own work 484) :
      TailTrace start l own mid false (events ++ zEvents work)

structure Record (start : CPU) (l : Layout) (own : Nat) (s : CPU) (flag : Bool)
    (events : Trace) : Prop where
  phases : ∃ mid front tail,
    Walk (machine start l own) firstSites 32 s front mid ∧ Ready start l own mid 240 ∧
    TailTrace start l own mid flag tail ∧ events = front ++ scanEvents mid ++ tail

structure Body (start : CPU) (l : Layout) (own : Nat) (s : CPU) (events : Trace) (out : CPU) : Prop where
  path : Path false start s events out
  record : Record start l own s (infinity l s.mem) events
  effects : ∃ m, PlanExecution l (stages (infinity l s.mem)) s.mem m ∧ Finish l (infinity l s.mem) m out.mem
  pc : out.pc = start.pc + 512#64
  sp : out.reg 2 = l.work
  retained : ∀ i : Fin 13, i.val ≠ 0 →
    out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  platform : out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4

variable {l : Layout} {own : Nat} {s start out : CPU} {es : Trace}

structure Scanned (start : CPU) (l : Layout) (own : Nat) (s mid : CPU) (front : Trace)
    (slots : Crypto.BlsMiller.Slot → Option Crypto.BlsG2Double.Pair) : Prop where
  walk : Walk (machine start l own) firstSites 32 s front mid
  ready : Ready start l own mid 240
  step : Midway (machine start l own) s mid slots
  route : (routed mid).pc = start.pc + (if infinity l s.mem then 512#64 else 268#64)
  mem : (routed mid).mem = mid.mem

theorem scan_body (entry : Ready start l own s 32) (h : Inputs l s.mem) :
    ∃ mid front slots, Scanned start l own s mid front slots := by
  have valid := entry.ctx.bounds.space.valid
  have dbl := entry.ctx.bounds.kind
  obtain ⟨mid,front,slots,w,ready,step,_⟩ :=
    run_first (m := machine start l own) (cpu := s) (plan := firstSites)
      (start := 32) (stop := 240) dbl valid (single start l own) h entry first_checked first_plan_exact
  change Ready start l own mid 240 at ready
  have z := step.effects.untouched valid (k := .z) (by change 192 + 96 ≤ 288; decide) (by decide +kernel)
  have r : (routed mid).pc = start.pc + (if infinity l s.mem then 512#64 else 268#64) ∧
    (routed mid).mem = mid.mem := by
    rw [routed_eq]
    exact route mid ready.pointers h z (base := start.pc) ready.pc
  exact ⟨mid,front,slots,w,ready,step,r.1,r.2⟩

variable {mid : CPU} {front : Trace}
  {slots : Crypto.BlsMiller.Slot → Option Crypto.BlsG2Double.Pair}

theorem resume_body {resume : CPU} (step : Midway (machine start l own) s mid slots)
    (h : Inputs l s.mem) (flag : infinity l s.mem = false) (mem : resume.mem = mid.mem)
    (next : Ready start l own resume 268) :
    ∃ work tail, Walk (machine start l own) remainingSites 268 resume tail work ∧
      Ready start l own work 484 ∧ PlanExecution l (stages (infinity l s.mem)) s.mem work.mem :=
  run_remaining (plan := remainingSites) (start := 268) (stop := 484) (resume := resume)
    step next.ctx.bounds.kind next.ctx.bounds.space.valid (single start l own) h flag mem next
    remaining_checked remaining_plan_exact

theorem finish_body (entry : Ready start l own s 32) (h : Inputs l s.mem)
    (scan : Scanned start l own s mid front slots) :
    ∃ es out, Body start l own s es out := by
  obtain ⟨w,ready,step,pc,mem⟩ := scan
  have a := sequence_of w
  have routePath := scan_path ready
  have p := scan_pointers ready.pointers
  have valid := entry.ctx.bounds.space.valid
  have dbl := entry.ctx.bounds.kind
  have reg (i : Fin 13) (nz : i.val ≠ 0) := (scan_saved mid i).trans (a.retained i nz)
  have gp := (scan_keep mid 3 (by decide)).trans a.platform.1
  have tp := (scan_keep mid 4 (by decide)).trans a.platform.2
  cases flag : infinity l s.mem with
  | true =>
    refine ⟨front ++ scanEvents mid ++ [],routed mid,(a.path.append routePath).append (.nil _),
      ⟨mid,front,[],w,ready,?_,rfl⟩,⟨mid.mem,?_,?_⟩,?_,p.sp,reg,gp,tp⟩
    · rw [flag]
      exact .skip
    · rw [flag]
      exact step.effects
    · rw [flag]
      exact ⟨fun _ => mem,by simp,fun q _ => congrArg (fun m : Arm64.Memory => m.cells q) mem⟩
    · rw [pc,flag]
      rfl
  | false =>
    have next : Ready start l own (routed mid) 268 :=
      ⟨ready.ctx.advance routePath,p,by rw [pc,flag]; rfl⟩
    obtain ⟨work,tail,walk,done,steps⟩ :=
      resume_body (resume := routed mid) step h flag mem next
    change Ready start l own work 484 at done
    have b := sequence_of walk
    obtain ⟨finish,exit,_⟩ := copy_effect_z valid dbl done.pointers
    refine ⟨front ++ scanEvents mid ++ (tail ++ zEvents work),copiedZ work,
      (a.path.append routePath).append (b.path.append (z_path done)),
      ⟨mid,front,tail ++ zEvents work,w,ready,?_,rfl⟩,⟨work.mem,steps,?_⟩,?_,
      (z_keep work 2 (by decide)).trans done.pointers.sp,
      fun i nz => (z_saved work i).trans ((b.retained i nz).trans (reg i nz)),
      (z_keep work 3 (by decide)).trans (b.platform.1.trans gp),
      (z_keep work 4 (by decide)).trans (b.platform.2.trans tp)⟩
    · rw [flag]
      exact .finite walk done
    · rw [flag]
      exact finish
    · rw [exit,done.pc,BitVec.add_assoc]
      rfl

theorem body (entry : Ready start l own s 32) (h : Inputs l s.mem) :
    ∃ es out, Body start l own s es out := by
  obtain ⟨_,_,_,scan⟩ := scan_body entry h
  exact finish_body entry h scan

theorem Body.outputs (run : Body start l own s es out)
    (entry : Ready start l own s 32) (h : Inputs l s.mem) :
    pointValue out.mem l.line = (result l s.mem).line ∧
    pointValue out.mem l.t = (result l s.mem).point := by
  obtain ⟨_,steps,finish⟩ := run.effects
  exact written_result entry.ctx.bounds.space.valid entry.ctx.bounds.kind h steps finish

theorem Body.saved {size : Nat} (run : Body start l own s es out)
    (entry : Ready start l own s 32) (part : Partition l own size)
    (p : Crypto.RISCV64.Addr) (hit : (saves l own size).Contains p) :
    out.mem.cells p = s.mem.cells p := by
  obtain ⟨_,steps,finish⟩ := run.effects
  have space := entry.ctx.bounds.space
  refine (finish.frame p ?_).trans (steps.keeps_saves part space.toExtents p hit)
  intro inside
  exact part.bank space.toExtents .state p
    ⟨Layout.inside space.valid (k := .z) (by change 192 + 96 ≤ 288; decide) p inside,hit⟩

#print axioms scan_body
#print axioms resume_body
#print axioms finish_body
#print axioms body
#print axioms Body.outputs
#print axioms Body.saved

end Crypto.BlsMillerDouble.RISCV64
