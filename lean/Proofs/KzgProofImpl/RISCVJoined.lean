import Proofs.KzgQuotientInDomain.RISCVEqual
import Proofs.KzgEvaluate.RISCVEqual
import Proofs.KzgProofImpl.RISCVDomainBudget

namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)

set_option maxRecDepth 19000
set_option maxHeartbeats 680000

namespace DomainSerial
open Crypto.Kzg.QuotientInDomain.RISCV64.DomainSerial
open Crypto.Kzg.Domain.Qualified.RISCV64 (Call Environment Scheduled PublicCall paired_scheduled)

theorem paired_bound {i j : Addr} (a : Call i) (b : Call j)
    (ea : Environment i a.cpu) (eb : Environment j b.cpu) (base : i = j)
    (stack : a.cpu.reg 2#5 = b.cpu.reg 2#5)
    (dest : a.cpu.reg 10#5 = b.cpu.reg 10#5)
    (link : a.cpu.reg 1#5 = b.cpu.reg 1#5) :
    ∃ es u v, es.length ≤ Domain.Qualified.RISCV64.stepBound ∧ Scheduled a ea es u ∧ Scheduled b eb es v := by
  subst j
  exact Domain.Qualified.RISCV64.paired_budget ea eb (show PublicCall a b from ⟨stack,dest,link⟩)
end DomainSerial


variable {base : Addr}
theorem joined {c d : Caller base} (ea : c.Environment) (eb : d.Environment) (same : SameCaller c d) :
    ∃ u v es, es.length ≤ instructionBound c.ctx ∧ Execution c ea es u ∧ Execution d eb es v ∧ ScheduledResult c u ∧ ScheduledResult d v ∧ Allowed c es ∧ Allowed d es := by
  obtain ⟨_,_,a⟩ := c.enter ea
  obtain ⟨_,_,b⟩ := d.enter eb
  obtain ⟨_,o⟩ := c.origin
  obtain ⟨_,p⟩ := d.origin
  have x := c.dispatch
  have y := d.dispatch
  have pub := same.1
  have sp : (callee c.ctx).reg 2#5 = (callee d.ctx).reg 2#5 := by rw [x.stack,y.stack,pub.stack]
  have dst : (callee c.ctx).reg 10#5 = (callee d.ctx).reg 10#5 := by rw [x.first,y.first,pub.req]
  obtain ⟨es,s,t,bound,first,last⟩ := DomainSerial.paired_bound a.call b.call a.ambient b.ambient
    pub.domain_eq sp dst (x.ret.trans (pub.resume_eq.trans y.ret.symm))
  have l : Visit a es s := ⟨first⟩
  have r : Visit b es t := ⟨last⟩
  have h := c.resources
  have g := d.resources
  obtain ⟨_,_,tail,left,right,n⟩ := suffix_pair (l.returned o) (r.returned p) pub same.2
    h.inputs g.inputs h.link g.link
  obtain ⟨u,run,good,rights⟩ := l.complete o left
  obtain ⟨v,run₂,good₂,rights₂⟩ := r.complete p right
  obtain ⟨eq,count⟩ := prelude_public pub h.ready g.ready h.live g.live
  refine ⟨u,v,_,?_,run,?_,good,good₂,rights,?_⟩
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add count bound) n
  · rw [eq];exact run₂
  · rw [eq];exact rights₂

#print axioms joined
end Crypto.Kzg.Evaluate.RISCV64

namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)

set_option maxRecDepth 19000
set_option maxHeartbeats 680000

namespace DomainSerial
open Crypto.Kzg.Domain.Qualified.RISCV64 (Call Environment Scheduled PublicCall paired_scheduled)

theorem paired_bound {i j : Addr} (a : Call i) (b : Call j)
    (ea : Environment i a.cpu) (eb : Environment j b.cpu) (base : i = j)
    (stack : a.cpu.reg 2#5 = b.cpu.reg 2#5)
    (dest : a.cpu.reg 10#5 = b.cpu.reg 10#5)
    (link : a.cpu.reg 1#5 = b.cpu.reg 1#5) :
    ∃ es u v, es.length ≤ Domain.Qualified.RISCV64.stepBound ∧ Scheduled a ea es u ∧ Scheduled b eb es v := by
  subst j
  exact Domain.Qualified.RISCV64.paired_budget ea eb (show PublicCall a b from ⟨stack,dest,link⟩)
end DomainSerial


variable {base : Addr}
theorem joined {c d : Caller base} (ea : c.Environment) (eb : d.Environment) (same : SameCaller c d) :
    ∃ u v es, es.length ≤ instructionBound c.ctx ∧ Execution c ea es u ∧ Execution d eb es v ∧ ScheduledResult c u ∧ ScheduledResult d v ∧ Allowed c es ∧ Allowed d es := by
  obtain ⟨_,_,a⟩ := c.enter ea
  obtain ⟨_,_,b⟩ := d.enter eb
  obtain ⟨_,o⟩ := c.origin
  obtain ⟨_,p⟩ := d.origin
  have x := c.dispatch
  have y := d.dispatch
  have pub := same.1
  have sp : (callee c.ctx).reg 2#5 = (callee d.ctx).reg 2#5 := by rw [x.stack,y.stack,pub.stack]
  have dst : (callee c.ctx).reg 10#5 = (callee d.ctx).reg 10#5 := by rw [x.first,y.first,pub.req]
  obtain ⟨es,s,t,bound,first,last⟩ := DomainSerial.paired_bound a.call b.call a.ambient b.ambient
    pub.domain_eq sp dst (x.ret.trans (pub.resume_eq.trans y.ret.symm))
  have l : Visit a es s := ⟨first⟩
  have r : Visit b es t := ⟨last⟩
  have h := c.resources
  have g := d.resources
  obtain ⟨_,_,tail,left,right,n⟩ := suffix_pair (l.returned o) (r.returned p) pub same.2
    h.inputs g.inputs h.link g.link
  obtain ⟨u,run,good,rights⟩ := l.complete o left
  obtain ⟨v,run₂,good₂,rights₂⟩ := r.complete p right
  obtain ⟨eq,count⟩ := prelude_public pub h.ready g.ready h.live g.live
  refine ⟨u,v,_,?_,run,?_,good,good₂,rights,?_⟩
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add count bound) n
  · rw [eq];exact run₂
  · rw [eq];exact rights₂

#print axioms joined
end Crypto.Kzg.QuotientInDomain.RISCV64
