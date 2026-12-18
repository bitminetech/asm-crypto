import Proofs.BlsMillerDouble.X86Scan
import Proofs.BlsMillerDouble.X86ZPath

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1850000
namespace Crypto.BlsMillerDouble.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsG2Double.X86_64 (FeatureProfile wrapperEvents)
open Crypto.BlsMiller (Layout Walk Inputs PlanExecution Partition saves owned)
open Crypto.BlsMiller.X86_64 (Path)
open Crypto.BlsG2Double (pointValue)
open Crypto.ChaCha20.X86_64 (execute)

variable [FeatureProfile]
abbrev Trace := List Event

inductive TailTrace (start : Cpu) (a : Authority) (l : Layout) (own : Nat) (mid : Cpu) : Bool → Trace → Prop
  | skip : TailTrace start a l own mid true []
  | finite {work : Cpu} {events : Trace}
      (walk : Walk (machine start a l own) remainingSites 445 (routed mid) events work)
      (ready : Ready start a l own work 781)
      (len : (wrapperEvents copyZ work).length = copyZ.length) :
      TailTrace start a l own mid false (events ++ wrapperEvents copyZ work)

structure Record (start : Cpu) (a : Authority) (l : Layout) (own : Nat) (s : Cpu) (flag : Bool)
    (events : Trace) : Prop where
  phases : ∃ mid front tail,
    Walk (machine start a l own) firstSites 29 s front mid ∧ Ready start a l own mid 343 ∧
    (scanEvents mid).length = scan.length ∧
    TailTrace start a l own mid flag tail ∧ events = front ++ scanEvents mid ++ tail

structure Body (start : Cpu) (a : Authority) (l : Layout) (own : Nat) (s : Cpu) (events : Trace) (out : Cpu) : Prop where
  path : Path false start a s events out
  record : Record start a l own s (infinity l (byteView s.mem)) events
  effects : ∃ m, PlanExecution l (stages (infinity l (byteView s.mem))) (byteView s.mem) m ∧
    Finish l (infinity l (byteView s.mem)) m (byteView out.mem)
  pc : out.rip = start.rip + 963#64
  sp : out.regs.get .rsp = l.work
  live : out.ms = none

variable {l : Layout} {own : Nat} {start s out : Cpu} {a : Authority} {es : Trace}

theorem body (entry : Ready start a l own s 29) (h : Inputs l (byteView s.mem)) :
    ∃ es out, Body start a l own s es out := by
  have v := entry.ctx.bounds.space.valid
  have dbl := entry.ctx.bounds.kind
  obtain ⟨mid,front,slots,w,ready,step,_⟩ :=
    run_first (m := machine start a l own) (cpu := s) (plan := firstSites)
      (start := 29) (stop := 343) dbl v (single start a l own) h entry first_certified first_plan_exact
  change Ready start a l own mid 343 at ready
  have z := step.effects.untouched v (k := .z) (by change 192 + 96 ≤ 288; decide) (by decide +kernel)
  have first := sequence_of w
  obtain ⟨branch,resume,mem,len⟩ := scan_path ready h z
  have same := congrArg byteView mem
  cases flag : infinity l (byteView s.mem) with
  | true =>
    rw [flag] at resume
    change Ready start a l own (routed mid) 963 at resume
    refine ⟨front ++ scanEvents mid ++ [],routed mid,(first.path.append branch).append (.nil _),
      ⟨mid,front,[],w,ready,len,?_,rfl⟩,⟨byteView mid.mem,?_,?_⟩,resume.pc,
      resume.pointers.sp,resume.live⟩
    · rw [flag]; exact .skip
    · rw [flag]; exact step.effects
    · rw [flag]
      exact ⟨fun _ => same,by simp,fun q _ => congrArg (fun m : Arm64.Memory => m.cells q) same⟩
  | false =>
    rw [flag] at resume
    change Ready start a l own (routed mid) 445 at resume
    obtain ⟨work,tail,walk,done,steps⟩ := run_remaining (plan := remainingSites)
      (start := 445) (stop := 781) (resume := routed mid) step dbl v (single start a l own)
      h flag same resume remaining_certified remaining_plan_exact
    change Ready start a l own work 781 at done
    have second := sequence_of walk
    obtain ⟨last,finish,pc,stack,running,count⟩ := z_path done
    refine ⟨front ++ scanEvents mid ++ (tail ++ wrapperEvents copyZ work),execute copyZ work,
      (first.path.append branch).append (second.path.append last),
      ⟨mid,front,tail ++ wrapperEvents copyZ work,w,ready,len,?_,rfl⟩,⟨byteView work.mem,steps,?_⟩,
      pc,stack,running⟩
    · rw [flag]; exact .finite walk done count
    · rw [flag]; exact finish

theorem Body.outputs (run : Body start a l own s es out)
    (entry : Ready start a l own s 29) (h : Inputs l (byteView s.mem)) :
    pointValue (byteView out.mem) l.line = (result l (byteView s.mem)).line ∧
    pointValue (byteView out.mem) l.t = (result l (byteView s.mem)).point := by
  obtain ⟨_,steps,finish⟩ := run.effects
  exact written_result entry.ctx.bounds.space.valid entry.ctx.bounds.kind h steps finish

theorem Body.saved {size : Nat} (run : Body start a l own s es out)
    (entry : Ready start a l own s 29) (part : Partition l own size)
    (p : Val) (hit : (saves l own size).Contains p) :
    (byteView out.mem).cells p = (byteView s.mem).cells p := by
  obtain ⟨_,steps,finish⟩ := run.effects
  have space := entry.ctx.bounds.space
  refine (finish.frame p ?_).trans (steps.keeps_saves part space.toExtents p hit)
  intro inside
  exact part.bank space.toExtents .state p
    ⟨Layout.inside space.valid (k := .z) (by change 192 + 96 ≤ 288; decide) p inside,hit⟩


theorem Body.outside (run : Body start a l own s es out)
    (entry : Ready start a l own s 29) (p : Val) (no : ¬owned l own p) :
    (byteView out.mem).cells p = (byteView s.mem).cells p := by
  obtain ⟨_,steps,finish⟩ := run.effects
  have space := entry.ctx.bounds.space
  refine (finish.frame p ?_).trans (steps.outside space.valid p ?_ ?_)
  · exact fun hit => no (space.owned_slot (k := .z) (by change 192 + 96 ≤ 288; decide)
      (by decide) p hit)
  · exact fun hit => no (.inr (.inr (space.toGeometry.spill_inside space.toExtents p hit)))
  · exact fun _ w hit => no (space.owned_bank w p hit)

#print axioms body
#print axioms Body.outputs
#print axioms Body.saved
#print axioms Body.outside

end Crypto.BlsMillerDouble.X86_64
