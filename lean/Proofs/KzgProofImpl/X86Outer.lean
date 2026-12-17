import Proofs.KzgProofImpl.X86Joined
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

namespace Crypto.Kzg.ProofImpl.X86_64.Outer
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
    (run : Crypto.Kzg.FrPow.X86_64.LinkedSchedule base auth env tick s es out)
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


open Crypto.P256.ModAdd.X86_64 (dataAccesses local_memory_effect)

private theorem accesses (s : Cpu) (m : Mem) (i : Instr) :
    dataAccesses {s with mem := m} i = dataAccesses s i := by
  unfold dataAccesses
  split <;> first | rfl | exact Crypto.X86_64.dataAccesses_replace i s m

variable {a : Authority} {sc : BorrowScope} {env : Environment sc} {tick : Nat}
  {adx : Bool} {base : Val} {s t : Cpu} {es : List Event}

private theorem add_outside {bytes : List (Array UInt8)} {base : Val} {a : Authority}
    {s t : Cpu} {es : List Event}
    (run : Crypto.P256.ModAdd.X86_64.ScheduledExecution bytes base a env tick s es t)
    (p : Val) (held : ∀ k v, (env.memory k v).read p = v.mem.read p) (readonly : ¬a.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step n s t i events data live _ form seen grants _ ih =>
    obtain ⟨effect,touch,memory,_⟩ := Crypto.P256.ModAdd.X86_64.local_memory_effect {s with mem := env.memory n s} (env.memory n s) i data form live ((accesses _ _ _).trans seen) (fun _ _ => rfl)
    have unstored : ¬effect.touches p := by
      intro hit
      obtain ⟨u,present,writes,witness⟩ := touch p hit
      exact readonly (by simpa [writes] using (grants.2 u present p witness).2)
    exact ih.trans (by rw [memory]; exact (effect.frame _ _ unstored).trans (held n s))

private theorem sub_outside {bytes : List (Array UInt8)} {base : Val} {a : Authority}
    {s t : Cpu} {es : List Event}
    (run : Crypto.Kzg.FrSub.X86_64.ScheduledExecution bytes base a env tick s es t)
    (p : Val) (held : ∀ k v, (env.memory k v).read p = v.mem.read p) (readonly : ¬a.writable p) : t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step n s t i events data live _ form seen grants _ ih =>
    obtain ⟨effect,touch,memory,_⟩ := Crypto.P256.ModAdd.X86_64.local_memory_effect {s with mem := env.memory n s} (env.memory n s) i data form live ((accesses _ _ _).trans seen) (fun _ _ => rfl)
    have unstored : ¬effect.touches p := by
      intro hit
      obtain ⟨u,present,writes,witness⟩ := touch p hit
      exact readonly (by simpa [writes] using (grants.2 u present p witness).2)
    exact ih.trans (by rw [memory]; exact (effect.frame _ _ unstored).trans (held n s))


private theorem batch_frame (run : BatchInverse.X86_64.Schedule adx base a env tick s es t)
    (p : Val) (held : ∀ k v, (env.memory k v).read p = v.mem.read p) (ro : ¬a.writable p) :
    t.mem.read p = s.mem.read p := by
  induction run with
  | main path | header path => exact wrapper_frame path p held ro
  | child path => exact root_frame path p held ro
  | append _ _ ih jh => exact jh.trans ih

section
open Crypto.Kzg.Evaluate.X86_64

private theorem Evaluate_frame (run : Evaluate.X86_64.Schedule adx base a env tick s es t)
    (p : Val) (held : ∀ k v, (env.memory k v).read p = v.mem.read p) (ro : ¬a.writable p) :
    t.mem.read p = s.mem.read p := by
  induction run with
  | main path => exact wrapper_frame path p held ro
  | child path => exact batch_frame path p held ro
  | add path => exact add_outside path p held ro
  | sub path => exact sub_outside path p held ro
  | append _ _ ih jh => exact jh.trans ih

theorem Evaluate_outside {c : Evaluate.X86_64.Context} {env : Environment c.scope}
    (run : Evaluate.X86_64.Scheduled c env es t) (p : Val)
    (held : ∀ k v, (env.memory k v).read p = v.mem.read p)
    (away : ¬c.scope.exclusive p) : t.mem.read p = c.entry.mem.read p := by
  obtain ⟨m,e,fs,gs,u,_,v,r⟩ := run
  have ro := mt (e.resources.rights.write p) away
  have child := QuotientInDomain.X86_64.DomainSerial.frame v.run p
    (fun k s => held ((preludeTrace c).length + k) s) (mt (e.resources.dispatched.own p) away)
  exact (Evaluate_frame r p held ro).trans (child.trans (Evaluate_frame e.run p held ro))

end

section
open Crypto.Kzg.QuotientInDomain.X86_64

private theorem QuotientInDomain_frame (run : QuotientInDomain.X86_64.Schedule adx base a env tick s es t)
    (p : Val) (held : ∀ k v, (env.memory k v).read p = v.mem.read p) (ro : ¬a.writable p) :
    t.mem.read p = s.mem.read p := by
  induction run with
  | main path => exact wrapper_frame path p held ro
  | child path => exact batch_frame path p held ro
  | add path => exact add_outside path p held ro
  | sub path => exact sub_outside path p held ro
  | append _ _ ih jh => exact jh.trans ih

theorem QuotientInDomain_outside {c : QuotientInDomain.X86_64.Context} {env : Environment c.scope}
    (run : QuotientInDomain.X86_64.Scheduled c env es t) (p : Val)
    (held : ∀ k v, (env.memory k v).read p = v.mem.read p)
    (away : ¬c.scope.exclusive p) : t.mem.read p = c.entry.mem.read p := by
  obtain ⟨m,e,fs,gs,u,_,v,r⟩ := run
  have ro := mt (e.resources.rights.write p) away
  have child := QuotientInDomain.X86_64.DomainSerial.frame v.run p
    (fun k s => held ((preludeTrace c).length + k) s) (mt (e.resources.dispatched.own p) away)
  exact (QuotientInDomain_frame r p held ro).trans (child.trans (QuotientInDomain_frame e.run p held ro))

end

end Crypto.Kzg.ProofImpl.X86_64.Outer
