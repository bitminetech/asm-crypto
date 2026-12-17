import Proofs.KzgQuotientInDomain.X86Equal
import Proofs.KzgEvaluate.X86Equal
import Proofs.KzgProofImpl.X86DomainBudget

namespace Crypto.Kzg.Evaluate.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

set_option maxHeartbeats 700000
set_option maxRecDepth 18000

namespace DomainSerial
open Crypto.Kzg.QuotientInDomain.X86_64.DomainSerial
open Crypto.Kzg.Domain.Qualified.X86_64 (Profile Call Scheduled PublicCall)

theorem paired_bound {p q : Profile} {i j : Val} (a : Call p i) (b : Call q j)
    (ea : Domain.Qualified.X86_64.Environment a.ready) (eb : Domain.Qualified.X86_64.Environment b.ready)
    (profile : p = q) (base : i = j)
    (stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp)
    (dest : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi)
    (link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)) :
    ∃ es u v, es.length ≤ Domain.Qualified.X86_64.stepBound p ∧ Domain.Qualified.X86_64.Scheduled a ea es u ∧ Domain.Qualified.X86_64.Scheduled b eb es v := by
  subst q j
  exact Domain.Qualified.X86_64.paired_budget ea eb (show PublicCall a b from ⟨stack,dest,link⟩)
end DomainSerial

theorem Resources.joined {c d : Context} (h : Resources c) (g : Resources d)
    (ea : Environment c.scope) (eb : Environment d.scope) (pub : Public c d) (point : c.point = d.point) :
    ∃ u v es, es.length ≤ instructionBound c ∧ Scheduled c ea es u ∧ Scheduled d eb es v ∧ Outcome c u ∧ Outcome d v ∧ Allowed c es ∧ Allowed d es := by
  obtain ⟨m,a⟩ := h.enter ea
  obtain ⟨n,b⟩ := g.enter eb
  have x := h.dispatched
  have y := g.dispatched
  have sp : (callee c).regs.get .rsp = (callee d).regs.get .rsp := by rw [x.stack,y.stack,pub.stack]
  have dst : (callee c).regs.get .rdi = (callee d).regs.get .rdi := by rw [x.first,y.first,pub.req]
  obtain ⟨es,s,t,bound,first,last⟩ := DomainSerial.paired_bound a.call b.call a.ambient b.ambient
    (by rw [Context.profile,Context.profile,pub.adx]) pub.domain_eq sp dst
    (a.ret.trans (pub.resume_eq.trans b.ret.symm))
  have l : Visit a es s := ⟨first⟩
  have r : Visit b es t := ⟨last⟩
  obtain ⟨_,_,tail,left,right,n⟩ := suffix_pair l.returned r.returned pub point h.inputs g.inputs
    h.link g.link l.intact r.intact
  obtain ⟨u,run,good,rights⟩ := l.complete left
  obtain ⟨v,run₂,good₂,rights₂⟩ := r.complete right
  obtain ⟨eq,count⟩ := prelude_public pub h.ready g.ready h.live g.live
  refine ⟨u,v,_,?_,run,?_,good,good₂,rights,?_⟩
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add count bound) n
  · rw [eq];exact run₂
  · rw [eq];exact rights₂

#print axioms Resources.joined
end Crypto.Kzg.Evaluate.X86_64

namespace Crypto.Kzg.QuotientInDomain.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

set_option maxHeartbeats 700000
set_option maxRecDepth 18000

namespace DomainSerial
open Crypto.Kzg.Domain.Qualified.X86_64 (Profile Call Scheduled PublicCall)

theorem paired_bound {p q : Profile} {i j : Val} (a : Call p i) (b : Call q j)
    (ea : Domain.Qualified.X86_64.Environment a.ready) (eb : Domain.Qualified.X86_64.Environment b.ready)
    (profile : p = q) (base : i = j)
    (stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp)
    (dest : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi)
    (link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)) :
    ∃ es u v, es.length ≤ Domain.Qualified.X86_64.stepBound p ∧ Domain.Qualified.X86_64.Scheduled a ea es u ∧ Domain.Qualified.X86_64.Scheduled b eb es v := by
  subst q j
  exact Domain.Qualified.X86_64.paired_budget ea eb (show PublicCall a b from ⟨stack,dest,link⟩)
end DomainSerial

theorem Resources.joined {c d : Context} (h : Resources c) (g : Resources d)
    (ea : Environment c.scope) (eb : Environment d.scope) (pub : Public c d) (point : c.point = d.point) :
    ∃ u v es, es.length ≤ instructionBound c ∧ Scheduled c ea es u ∧ Scheduled d eb es v ∧ Outcome c u ∧ Outcome d v ∧ Allowed c es ∧ Allowed d es := by
  obtain ⟨m,a⟩ := h.enter ea
  obtain ⟨n,b⟩ := g.enter eb
  have x := h.dispatched
  have y := g.dispatched
  have sp : (callee c).regs.get .rsp = (callee d).regs.get .rsp := by rw [x.stack,y.stack,pub.stack]
  have dst : (callee c).regs.get .rdi = (callee d).regs.get .rdi := by rw [x.first,y.first,pub.req]
  obtain ⟨es,s,t,bound,first,last⟩ := DomainSerial.paired_bound a.call b.call a.ambient b.ambient
    (by rw [Context.profile,Context.profile,pub.adx]) pub.domain_eq sp dst
    (a.ret.trans (pub.resume_eq.trans b.ret.symm))
  have l : Visit a es s := ⟨first⟩
  have r : Visit b es t := ⟨last⟩
  obtain ⟨_,_,tail,left,right,n⟩ := suffix_pair l.returned r.returned pub point h.inputs g.inputs
    h.link g.link l.intact r.intact
  obtain ⟨u,run,good,rights⟩ := l.complete left
  obtain ⟨v,run₂,good₂,rights₂⟩ := r.complete right
  obtain ⟨eq,count⟩ := prelude_public pub h.ready g.ready h.live g.live
  refine ⟨u,v,_,?_,run,?_,good,good₂,rights,?_⟩
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add count bound) n
  · rw [eq];exact run₂
  · rw [eq];exact rights₂

#print axioms Resources.joined
end Crypto.Kzg.QuotientInDomain.X86_64
