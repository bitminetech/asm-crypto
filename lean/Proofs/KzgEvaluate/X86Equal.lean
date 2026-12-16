import Proofs.KzgEvaluate.X86Scheduled

namespace Crypto.Kzg.Evaluate.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

set_option maxHeartbeats 700000
set_option maxRecDepth 18000

namespace DomainSerial
open Crypto.Kzg.QuotientInDomain.X86_64.DomainSerial
open Crypto.Kzg.Domain.Qualified.X86_64 (Profile Call Scheduled PublicCall)

theorem paired {p q : Profile} {i j : Val} (a : Call p i) (b : Call q j)
    (ea : Domain.Qualified.X86_64.Environment a.ready) (eb : Domain.Qualified.X86_64.Environment b.ready)
    (profile : p = q) (base : i = j)
    (stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp)
    (dest : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi)
    (link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)) :
    ∃ es u v, Domain.Qualified.X86_64.Scheduled a ea es u ∧ Domain.Qualified.X86_64.Scheduled b eb es v := by
  subst q j
  exact Domain.Qualified.X86_64.paired_scheduled ea eb (show PublicCall a b from ⟨stack,dest,link⟩)
end DomainSerial

def instructionBound (c : Context) :=
  25 + Domain.Qualified.X86_64.stepBound c.profile + suffixCost c

theorem Resources.complete {c : Context} (h : Resources c) (env : Environment c.scope) :
    ∃ out es, Scheduled c env es out ∧ es.length ≤ instructionBound c ∧ Outcome c out ∧ Allowed c es := by
  obtain ⟨m,e⟩ := h.enter env
  obtain ⟨fs,t,run,count⟩ := Domain.Qualified.X86_64.Invocation.executable e.call e.ambient
  have v : Visit e fs t := ⟨run⟩
  obtain ⟨u,_,es,a,_,n⟩ := suffix_pair v.returned v.returned ⟨rfl,rfl,rfl,rfl⟩ rfl
    h.inputs h.inputs h.link h.link v.intact v.intact
  obtain ⟨out,path,good,rights⟩ := v.complete a
  have bound := (prelude_public (c := c) (d := c) ⟨rfl,rfl,rfl,rfl⟩ h.ready h.ready h.live h.live).2
  refine ⟨out,_,path,?_,good,rights⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add bound count) n

theorem Resources.pair {c d : Context} (h : Resources c) (g : Resources d)
    (ea : Environment c.scope) (eb : Environment d.scope) (pub : Public c d) (point : c.point = d.point) :
    ∃ u v es, Scheduled c ea es u ∧ Scheduled d eb es v := by
  obtain ⟨m,a⟩ := h.enter ea
  obtain ⟨n,b⟩ := g.enter eb
  have x := h.dispatched
  have y := g.dispatched
  have sp : (callee c).regs.get .rsp = (callee d).regs.get .rsp := by rw [x.stack,y.stack,pub.stack]
  have dst : (callee c).regs.get .rdi = (callee d).regs.get .rdi := by rw [x.first,y.first,pub.req]
  obtain ⟨es,s,t,first,last⟩ := DomainSerial.paired a.call b.call a.ambient b.ambient
    (by rw [Context.profile,Context.profile,pub.adx]) pub.domain_eq sp dst
    (a.ret.trans (pub.resume_eq.trans b.ret.symm))
  have l : Visit a es s := ⟨first⟩
  have r : Visit b es t := ⟨last⟩
  obtain ⟨_,_,tail,left,right,_⟩ := suffix_pair l.returned r.returned pub point h.inputs g.inputs
    h.link g.link l.intact r.intact
  obtain ⟨u,p,_,_⟩ := l.complete left
  obtain ⟨v,q,_,_⟩ := r.complete right
  have eq := (prelude_public pub h.ready g.ready h.live g.live).1
  refine ⟨u,v,_,p,?_⟩
  rw [eq]
  exact q

structure Caller (base : Val) where
  ctx : Context
  pc : ctx.base = base
  resources : Resources ctx

variable {base : Val}

def Caller.Environment (c : Caller base) := Crypto.X86_64.Environment c.ctx.scope

def SameCaller (a b : Caller base) := Public a.ctx b.ctx ∧ a.ctx.point = b.ctx.point

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => Event → Nat
  scope := fun c => c.ctx.scope
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick s := env.permitted tick s
  result := fun c => Outcome c.ctx
  stepBound := fun c => instructionBound c.ctx
  scheduled := fun c => Scheduled c.ctx
  costed := fun c env profile events out cost => Scheduled c.ctx env events out ∧ cost = (events.map profile).sum
  samePublic := SameCaller

namespace kzg_evaluate

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out,es,run,bound,result,allowed⟩ := c.resources.complete env
    exact ⟨out,es,run,bound,result,fun e hit a member =>
      (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨left,right,es,p,q⟩ := a.resources.pair b.resources envA envB same.1 same.2
    exact ⟨left,right,es,(es.map profile).sum,⟨p,rfl⟩,⟨q,rfl⟩⟩

#print axioms equal
end kzg_evaluate

open Crypto.Kzg.BatchInverse (residue)

theorem reference_output {base} (c : Caller base) {out} (h : Outcome c.ctx out) :
    reference (residue (view c.ctx.entry) c.ctx.req.z) (c.ctx.req.inputs (view c.ctx.entry)) =
      .ok (residue (view out) c.ctx.req.result) := by
  rw [h.output]
  exact c.resources.inputs.valid.answer_eq

#print axioms reference_output
end Crypto.Kzg.Evaluate.X86_64
