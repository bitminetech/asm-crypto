import Proofs.KzgDomain.Qualified.X86Equal

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

namespace Crypto.Kzg.QuotientInDomain.X86_64.DomainSerial
open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.KzgBitReversal.X86_64 (ScheduledExecution local_memory_effect localAccesses_overlay)

open Crypto.X86_64 (ObservedByte)

private theorem wrapper_frame {Image : Type} {image : Family Image} {auth : Authority}
    {scope : BorrowScope} {env : Environment scope} {tick : Nat} {s out : Cpu} {events : List Event}
    (run : LinkedSchedule image auth env tick s events out) (p : Val)
    (held : ∀ k v, (env.memory k v).read p = v.mem.read p) (ro : ¬auth.writable p) :
    out.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step n s t r i trace data live _ form observed grants _ ih =>
    let v : Cpu := {s with mem := env.memory n s}
    have observes := (image.observes_overlay r s v.mem i).trans observed
    obtain ⟨effect, touch, memory, _⟩ := image.memory_effect form v v.mem data live observes (fun _ _ => rfl)
    have unstored : ¬effect.touches p := by
      intro hit
      obtain ⟨a, present, writes, witness⟩ := touch p hit
      exact ro (by simpa [writes] using (grants.2 a present p witness).2)
    exact ih.trans (by rw [memory]; exact (effect.frame _ _ unstored).trans (held n s))

private theorem root_frame {base : Val} {auth : Authority} {scope : BorrowScope}
    {env : Environment scope} {tick : Nat} {s out : Cpu} {es : List Event}
    (run : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.LinkedSchedule base auth env tick s es out)
    (p : Val) (held : ∀ k v, (env.memory k v).read p = v.mem.read p) (ro : ¬auth.writable p) :
    out.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step n s t i trace data live _ form grants _ ih =>
    have unstored : ¬ObservedByte data true p := by
      intro hit
      obtain ⟨a, present, writes, witness⟩ := hit
      exact ro (by simpa [writes] using (grants.2 a present p witness).2)
    exact ih.trans (((form.overlay (env.memory n s)).frame live p unstored).trans (held n s))

open Crypto.Kzg.Domain.Qualified.X86_64
private theorem reversal_frame {bytes : List (Array UInt8)} {entry : Val} {authority : Authority}
    {parent child : BorrowScope} {env : Crypto.X86_64.Environment parent} {start tick : Nat}
    {sub : ∀ p, child.protected p → parent.protected p} {use : ∀ p, child.exclusive p → parent.exclusive p}
    {s out : Cpu} {trace : List Event}
    (path : ScheduledExecution bytes entry authority (shifted env start sub use) tick s trace out)
    (access : ∀ e ∈ trace, CallAccess child (ReportedAccess e.1 e.2.1 e.2.2)) (p : Val)
    (held : ∀ k v, (env.memory k v).read p = v.mem.read p) (outside : ¬child.exclusive p) :
    out.mem.read p = s.mem.read p := by
  induction path with
  | nil => rfl
  | @step tick before out op tail data live fetched form observed grants later ih =>
    let actual : Cpu := {before with mem := env.memory (start + tick) before}
    have obs := (localAccesses_overlay before actual.mem op).trans observed
    obtain ⟨effect, writes, applied, _⟩ :=
      local_memory_effect op actual actual.mem data form live obs (fun _ _ => rfl)
    have away : ¬effect.touches p := fun hit => outside ((access _ List.mem_cons_self).2.1 p (writes p hit))
    have same : (step op actual).mem.read p = before.mem.read p := by
      rw [applied, effect.frame _ _ away]
      exact held _ _
    exact (ih (fun e h => access e (List.mem_cons_of_mem _ h))).trans same


theorem frame {profile : Profile} {base : Val} {c : Call profile base} {es : List Event} {out : Cpu}
    {env : Crypto.Kzg.Domain.Qualified.X86_64.Environment c.ready}
    (run : Scheduled c env es out) (q : Val)
    (held : ∀ k v, (env.memory k v).read q = v.mem.read q)
    (away : ¬(scope profile base c.cpu).exclusive q) : out.mem.read q = c.cpu.mem.read q := by
  have frozen : ¬c.ready.authority.writable q := mt (c.ready.permissions.write q) away
  cases run with
  | phases first root second bit last =>
    have a := wrapper_frame first.ran q held frozen
    have b := root_frame root.ran q held (fun hit => frozen hit.1.1)
    have d := wrapper_frame second.ran q held frozen
    have e := reversal_frame bit.ran bit.accesses q held (mt (c.ready.reversal_use second.ready q) away)
    have f := wrapper_frame last.ran q held frozen
    exact f.trans (e.trans (d.trans (b.trans a)))

end Crypto.Kzg.QuotientInDomain.X86_64.DomainSerial
