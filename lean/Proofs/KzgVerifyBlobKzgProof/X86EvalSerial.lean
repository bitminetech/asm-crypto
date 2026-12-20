import Proofs.KzgEvaluate.X86Equal
import Proofs.KzgVerifyBlobKzgProof.X86EvalDomain

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.Evaluate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment)
open Crypto.Kzg.FrPow.X86_64 (abiPlatform)

def quiet (c : Context) : Environment c.scope where
  memory := fun _ s => s.mem
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps := fun _ _ _ _ => rfl
  permitted := fun _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

namespace DomainSerial
open Crypto.Kzg.QuotientInDomain.X86_64.DomainSerial
open Crypto.Kzg.Domain.Qualified.X86_64 (Profile Call Scheduled PublicCall)

private theorem bounded {p q : Profile} {i j : Val} (a : Call p i) (b : Call q j)
    (ea : Domain.Qualified.X86_64.Environment a.ready) (eb : Domain.Qualified.X86_64.Environment b.ready)
    (profile : p = q) (base : i = j)
    (stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp)
    (dest : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi)
    (link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)) :
    ∃ es u v, Domain.Qualified.X86_64.Scheduled a ea es u ∧ Domain.Qualified.X86_64.Scheduled b eb es v ∧ es.length ≤ Domain.Qualified.X86_64.stepBound p := by
  subst q j
  exact Domain.Qualified.X86_64.paired_bounded ea eb (show PublicCall a b from ⟨stack,dest,link⟩)
end DomainSerial



open Crypto.X86_64.Linked (LinkedSchedule LinkedReplay)
open Crypto.Kzg.Evaluate.Image

private theorem quiet_schedule {c : Context} {s t : Cpu} {es : List Event}
    (r : LinkedReplay (mainFamily c.adx c.base) c.auth s es t) :
    LinkedSchedule (mainFamily c.adx c.base) c.auth (quiet c) 0 s es t := by
  suffices ∀ tick, LinkedSchedule (mainFamily c.adx c.base) c.auth (quiet c) tick s es t from this 0
  induction r with
  | nil => exact fun tick => .nil tick _
  | @step s t r i e data live fetched form observed auth _ ih =>
    intro tick
    have hold : ({s with mem := (quiet c).memory tick s} : Cpu) = s := by cases s;rfl
    exact .step (r := r) live (by rw [hold];exact fetched) form observed auth
      (by rw [hold];exact ih (tick+1))

theorem Resources.quietEntry {c : Context} (r : Resources c) :
    Entry c (quiet c) (callee c).mem := by
  have h := r.ready
  have e := initial_effect c.entry r.live
  have a := (h.reserve r.live).2.2.1
  have first : LinkedReplay (mainFamily c.adx c.base) c.auth c.entry
      (entryEvents c.entry) (reserved c.entry) :=
    fragment_replay (fragments c.adx).setupOK (by simp [Context.base]) h.code
      h.rights (h.captureRights r.live) e.live
  have last : LinkedReplay (mainFamily c.adx c.base) c.auth (reserved c.entry)
      (jumpEvents c (reserved c.entry)) (callee c) := by
    refine child_call_replay _ 43 (domainDelta c.adx) e.pc e.live r.domain.execute a.ready.code
      a.ready.rights (fragments c.adx).domainCallOK ?_ (by decide) ?_
    · cases c.adx <;> decide +kernel
    · have st : (reserved c.entry).regs.get .rsp = c.frame.low := e.stack
      rw [st]
      rintro _ ⟨j,hj,rfl⟩
      have g := BatchInverse.Scratch.link h.layout.good (by change 8 ≤ 400;decide)
      exact h.write _ (.inl (g.area h.layout.good _
        (Crypto.ARM64.Imported.caller_region_contains_offset _ g.valid j hj)))
  refine ⟨r,?_,KeepsBorrowed.refl _ _⟩
  exact .main (quiet_schedule (c := c) (first.append last))

inductive BlobRun (c : Context) : Cpu → List Event → Prop where
  | compose {es fs t u} (a : Entry c (quiet c) (callee c).mem) (v : Visit a es t)
      (last : Suffix c (overlay c (callee c) t) u fs) : BlobRun c u ((preludeTrace c ++ es) ++ fs)

variable {c : Context} {u : Cpu} {events : List Event}

theorem BlobRun.result (h : BlobRun c u events) : Result c.entry u := by
  cases h with | compose _ _ last => exact last.result

theorem BlobRun.platform (h : BlobRun c u events) : abiPlatform u = abiPlatform c.entry := by
  cases h with
  | compose a v last =>
    exact last.path.keeps_platform.trans (v.run.safe.1.platform.trans a.resources.dispatched.path.keeps_platform)

theorem BlobRun.outside (h : BlobRun c u events) (p : Val) (off : ¬c.scope.exclusive p) :
    u.mem.read p = c.entry.mem.read p := by
  cases h with
  | compose a v last =>
    have no := mt (a.resources.rights.write p) off
    exact (last.path.keeps_unwritable p no).trans (v.frozen p no)

theorem BlobRun.access (h : BlobRun c u events) : Allowed c events := by
  cases h with
  | compose a v last =>
    intro ev member
    have rights := a.resources.rights
    rcases List.mem_append.mp member with prev | tail
    · exact (List.mem_append.mp prev).elim (a.resources.dispatched.path.borrowed_accesses rights ev)
        (v.allowed ev)
    · exact last.path.borrowed_accesses rights ev tail

theorem Resources.eval_pair {c d : Context} (h : Resources c) (g : Resources d)
    (pub : Public c d) (point : c.point = d.point) :
    ∃ u v es, BlobRun c u es ∧ BlobRun d v es ∧ es.length ≤ instructionBound c := by
  have a := h.quietEntry
  have b := g.quietEntry
  have x := h.dispatched
  have y := g.dispatched
  have sp : (callee c).regs.get .rsp = (callee d).regs.get .rsp := by rw [x.stack,y.stack,pub.stack]
  have dst : (callee c).regs.get .rdi = (callee d).regs.get .rdi := by rw [x.first,y.first,pub.req]
  obtain ⟨es,s,t,first,last,count⟩ := DomainSerial.bounded a.call b.call a.ambient b.ambient
    (by rw [Context.profile,Context.profile,pub.adx]) pub.domain_eq sp dst
    (a.ret.trans (pub.resume_eq.trans b.ret.symm))
  have l : Visit a es s := ⟨first⟩
  have r : Visit b es t := ⟨last⟩
  obtain ⟨u,v,tail,left,right,cost⟩ := suffix_pair l.returned r.returned pub point h.inputs g.inputs
    h.link g.link l.intact r.intact

  have eq := prelude_public pub h.ready g.ready h.live g.live
  refine ⟨u,v,_,.compose a l left,?_,?_⟩
  · rw [eq.1]
    exact .compose b r right
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add eq.2 count) cost

#print axioms Resources.quietEntry
#print axioms BlobRun.result
#print axioms BlobRun.platform
#print axioms BlobRun.outside
#print axioms BlobRun.access
#print axioms Resources.eval_pair

end Crypto.Kzg.Evaluate.X86_64
