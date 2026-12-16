import Proofs.KzgQuotientInDomain.X86Visit

namespace Crypto.Kzg.QuotientInDomain.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess byteView)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)
open Crypto.Kzg.Domain.Qualified.X86_64 (scope shifted)

set_option maxHeartbeats 450000
set_option maxRecDepth 20000

variable {c d : Context} {s t u : Cpu} {m : Mem}
  {env : Environment c.scope} {e : Entry c env m} {es fs : List Event}

structure Outcome (c : Context) (out : Cpu) : Prop extends Result c.entry out where
  platform : abiPlatform out = abiPlatform c.entry
  frame : ∀ p, c.scope.protected p → ¬c.scope.exclusive p → out.mem.read p = c.entry.mem.read p

def Allowed (c : Context) (es : List Event) :=
  ∀ event ∈ es, CallAccess c.scope (ReportedAccess event.1 event.2.1 event.2.2)

def Scheduled (c : Context) (env : Environment c.scope) (events : List Event) (out : Cpu) :=
  ∃ (m : Mem) (e : Entry c env m) (es fs : List Event) (t : Cpu),
    events = (preludeTrace c ++ es) ++ fs ∧ Visit e es t ∧
    Schedule c.adx c.base c.auth env ((preludeTrace c).length + es.length) t fs out

private theorem Allowed.append (a : Allowed c es) (b : Allowed c fs) : Allowed c (es ++ fs) :=
  fun e he => (List.mem_append.mp he).elim (a e) (b e)

theorem Visit.allowed (v : Visit e es t) : Allowed c es := by
  intro event present
  have a := v.run.safe.2 event present
  have h := e.resources.dispatched
  exact ⟨fun p hp => h.cover p (a.1 p hp),fun p hp => h.own p (a.2.1 p hp),a.2.2⟩

theorem Visit.frozen (v : Visit e es t) (p : Val) (no : ¬c.auth.writable p) :
    (overlay c (callee c) t).mem.read p = c.entry.mem.read p := by
  have h := e.resources.dispatched
  have same := v.stable p (fun hit => no ((h.writable p hit).2.1))
  refine Eq.trans ?_ (h.path.keeps_unwritable p no)
  simpa only [view,byteView,Arm64.Memory.ofFn,Option.some.injEq,Prod.mk.injEq,true_and] using same

theorem Visit.intact (v : Visit e es t) : Intact c (overlay c (callee c) t) := by
  unfold Intact
  rw [Crypto.X86_64.byteView_read64,Crypto.X86_64.byteView_read64]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  exact same_cells (v.frozen _ (e.resources.link.frozen i.val i.isLt))

theorem Result.restore (l : Layout c.req c.frame) (r : Result c.entry u)
    (held : KeepsBorrowed c.scope u.mem.read m.read) : Result c.entry {u with mem := m} := by
  refine ⟨?_,r.status,r.pc,r.stack,r.live,r.saved⟩
  have eq : BatchInverse.residue (byteView m) c.req.dest.base = BatchInverse.residue (view u) c.req.dest.base :=
    BatchInverse.scalar_same (a := c.req.dest) (m := byteView m) (n := view u) l.valid.result rfl
      (fun p hp => same_cells (held p (.inr (.inr (.inr hp)))))
  change BatchInverse.residue (byteView m) c.req.dest.base = _
  exact eq.trans r.output

theorem Visit.complete (v : Visit e es t) (last : Suffix c (overlay c (callee c) t) u fs) :
    ∃ out, Scheduled c env ((preludeTrace c ++ es) ++ fs) out ∧ Outcome c out ∧
      Allowed c ((preludeTrace c ++ es) ++ fs) := by
  have h := e.resources
  have kept : KeepsBorrowed c.scope (overlay c (callee c) t).mem.read t.mem.read :=
    fun p hp => (overlay_in _ _ _ p hp).symm
  obtain ⟨n,path,hold⟩ := last.path.scheduled env h.rights c.held
    ((preludeTrace c).length + es.length) t.mem kept
  have platform : abiPlatform u = abiPlatform c.entry := last.path.keeps_platform.trans
    (v.run.safe.1.platform.trans h.dispatched.path.keeps_platform)
  have pre : Allowed c (preludeTrace c) := h.dispatched.path.borrowed_accesses h.rights
  refine ⟨{u with mem := n},⟨m,e,es,fs,t,rfl,v,path⟩,
    ⟨Result.restore (c := c) h.ready.layout last.result hold,platform,?_⟩,
    (pre.append v.allowed).append (last.path.borrowed_accesses h.rights)⟩
  intro p hp off
  have no : ¬c.auth.writable p := mt (h.rights.write p) off
  exact (hold p hp).trans ((last.path.keeps_unwritable p no).trans (v.frozen p no))

end Crypto.Kzg.QuotientInDomain.X86_64
