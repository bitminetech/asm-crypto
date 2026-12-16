import Proofs.KzgEvaluate.ARMSuffix

namespace Crypto.Kzg.Evaluate.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

structure Resources (c : Context) : Prop where
  ready : Ready c c.entry
  live : Live c.entry
  inputs : Inputs c
  domain : DomainImage c

variable {c d : Context} {s t u v : State}

namespace DomainSerial
open Crypto.Kzg.QuotientInDomain.ARM64.DomainSerial

open Crypto.Kzg.Domain.Qualified.ARM64 (Call Scheduled Invocation PublicCall stepBound)

theorem paired {i j : Address} (a : Call i) (b : Call j) (eq : i = j)
    (stack : a.cpu.sp = b.cpu.sp) (dest : a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0)
    (lr : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr) :
    ∃ es u v, Scheduled a (idle a) es u ∧ Scheduled b (idle b) es v ∧ es.length ≤ stepBound := by
  subst j
  obtain ⟨es,u,left⟩ := Invocation.executable a (idle a)
  obtain ⟨fs,v,right⟩ := Invocation.executable b (idle b)
  have shared : PublicCall a b := ⟨stack,dest,lr⟩
  have same := Scheduled.public_trace shared left right
  exact ⟨es,u,v,left,same.symm ▸ right,left.safe.1⟩

theorem returned (a : Dispatched c s) (im : DomainImage c) {es : List InstructionObservation}
    (run : Scheduled (a.call im) (idle (a.call im)) es t) :
    c.Path s es t ∧ ReturnedDomain c t := by
  have path : c.Path s es t := embed_domain (native run)
  have st : Stable c s t := fun p hp => frame run p hp
  exact ⟨path,a.result run.safe.2.1,a.active.step path (a.preserved st),a.shared st⟩

end DomainSerial

def instructionBound (c : Context) := 25 + Domain.Qualified.ARM64.stepBound + suffixCost c

theorem local_pair (same : Public c d) (a : Resources c) (b : Resources d)
    (lr : c.entry.readReg64 .lr = d.entry.readReg64 .lr) (point : c.point = d.point) :
    ∃ u v es, c.Path c.entry es u ∧ d.Path d.entry es v ∧
      es.length ≤ instructionBound c ∧ Result c.entry u ∧ Result d.entry v := by
  obtain ⟨eq,n⟩ := prelude_public same a.ready b.ready a.live b.live
  have x := a.ready.dispatch a.live
  have y := b.ready.dispatch b.live
  obtain ⟨es,s,t,left,right,count⟩ := DomainSerial.paired (x.call a.domain) (y.call b.domain)
    same.domain_eq (x.stack.trans ((congrArg BatchInverse.Stack.low same.stack).trans y.stack.symm))
    (x.first.trans ((congrArg Request.work same.req).trans y.first.symm))
    (x.ret.trans (same.resume_eq.trans y.ret.symm))
  obtain ⟨p,h⟩ := DomainSerial.returned x a.domain left
  obtain ⟨q,g⟩ := DomainSerial.returned y b.domain right
  obtain ⟨u,v,tail,first,second,bound⟩ := suffix_pair h g same point a.inputs b.inputs
    ⟨a.ready.stackAligned⟩ ⟨b.ready.stackAligned⟩ lr
  refine ⟨u,v,(preludeTrace c ++ es) ++ tail,(x.path.append p).append first.path,?_,?_,
    first.result,second.result⟩
  · rw [eq]
    exact (y.path.append q).append second.path
  · rw [List.length_append,List.length_append]
    exact Nat.add_le_add (Nat.add_le_add n count) bound

end Crypto.Kzg.Evaluate.ARM64
