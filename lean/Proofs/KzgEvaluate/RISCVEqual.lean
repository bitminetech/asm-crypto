import Proofs.KzgEvaluate.RISCVComplete
namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)

set_option maxRecDepth 19000
set_option maxHeartbeats 680000

namespace DomainSerial
open Crypto.Kzg.QuotientInDomain.RISCV64.DomainSerial
open Crypto.Kzg.Domain.Qualified.RISCV64 (Call Environment Scheduled PublicCall paired_scheduled)

theorem paired {i j : Addr} (a : Call i) (b : Call j)
    (ea : Environment i a.cpu) (eb : Environment j b.cpu) (base : i = j)
    (stack : a.cpu.reg 2#5 = b.cpu.reg 2#5)
    (dest : a.cpu.reg 10#5 = b.cpu.reg 10#5)
    (link : a.cpu.reg 1#5 = b.cpu.reg 1#5) :
    ∃ es u v, Scheduled a ea es u ∧ Scheduled b eb es v := by
  subst j
  exact paired_scheduled ea eb (show PublicCall a b from ⟨stack,dest,link⟩)
end DomainSerial

def instructionBound (c : Context) := 25 + Domain.Qualified.RISCV64.stepBound + suffixCost c

variable {base : Addr}

theorem Caller.complete (c : Caller base) (env : c.Environment) :
    ∃ out es, Execution c env es out ∧ es.length ≤ instructionBound c.ctx ∧
      ScheduledResult c out ∧ Allowed c es := by
  obtain ⟨_,_,e⟩ := c.enter env
  obtain ⟨s,o⟩ := c.origin
  obtain ⟨fs,t,run,count⟩ := Domain.Qualified.RISCV64.executable e.call e.ambient
  have v : Visit e fs t := ⟨run⟩
  have r := c.resources
  obtain ⟨u,_,es,a,_,n⟩ := suffix_pair (v.returned o) (v.returned o) ⟨rfl,rfl,rfl⟩ rfl
    r.inputs r.inputs r.link r.link
  obtain ⟨out,path,good,rights⟩ := v.complete o a
  have bound := (prelude_public (c := c.ctx) (d := c.ctx) ⟨rfl,rfl,rfl⟩ r.ready r.ready r.live r.live).2
  refine ⟨out,_,path,?_,good,rights⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (Nat.add_le_add bound count) n

def SameCaller (c d : Caller base) := Public c.ctx d.ctx ∧ c.ctx.point = d.ctx.point

theorem paired {c d : Caller base} (ea : c.Environment) (eb : d.Environment) (same : SameCaller c d) :
    ∃ u v es, Execution c ea es u ∧ Execution d eb es v := by
  obtain ⟨_,_,a⟩ := c.enter ea
  obtain ⟨_,_,b⟩ := d.enter eb
  obtain ⟨_,o⟩ := c.origin
  obtain ⟨_,p⟩ := d.origin
  have x := c.dispatch
  have y := d.dispatch
  have pub := same.1
  have sp : (callee c.ctx).reg 2#5 = (callee d.ctx).reg 2#5 := by rw [x.stack,y.stack,pub.stack]
  have dst : (callee c.ctx).reg 10#5 = (callee d.ctx).reg 10#5 := by rw [x.first,y.first,pub.req]
  obtain ⟨es,s,t,first,last⟩ := DomainSerial.paired a.call b.call a.ambient b.ambient
    pub.domain_eq sp dst (x.ret.trans (pub.resume_eq.trans y.ret.symm))
  have l : Visit a es s := ⟨first⟩
  have r : Visit b es t := ⟨last⟩
  have h := c.resources
  have g := d.resources
  obtain ⟨_,_,tail,left,right,_⟩ := suffix_pair (l.returned o) (r.returned p) pub same.2
    h.inputs g.inputs h.link g.link
  obtain ⟨u,run,_,_⟩ := l.complete o left
  obtain ⟨v,lastRun,_,_⟩ := r.complete p right
  have eq := (prelude_public pub h.ready g.ready h.live g.live).1
  refine ⟨u,v,_,run,?_⟩
  rw [eq]
  exact lastRun

noncomputable def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => List Access → Nat
  scope := fun c => sc c.cpu
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s
  permittedEnvironment env tick s := env.permitted tick s
  result := ScheduledResult
  stepBound := fun c => instructionBound c.ctx
  scheduled := Execution
  costed := fun c env profile events out cost => Execution c env events out ∧ cost = (events.map profile).sum
  samePublic := SameCaller

namespace kzg_evaluate

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun p => p.1)
  · intro base c env
    obtain ⟨out,e,native,bound,result,rights⟩ := c.complete env
    refine ⟨out,e,native,bound,result,?_⟩
    intro observed hit access present
    obtain ⟨a,found,rfl⟩ := List.mem_map.mp present
    exact rights observed hit a found
  · intro base a b ea eb same profile
    obtain ⟨x,y,e,left,right⟩ := paired ea eb same
    exact ⟨x,y,e,(e.map profile).sum,⟨left,rfl⟩,⟨right,rfl⟩⟩

#print axioms equal

end kzg_evaluate
end Crypto.Kzg.Evaluate.RISCV64
