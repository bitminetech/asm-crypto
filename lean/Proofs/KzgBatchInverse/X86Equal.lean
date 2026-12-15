import Proofs.KzgBatchInverse.X86Owned
namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline X86
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256 (BorrowedNative)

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
  result := CallerResult
  stepBound := fun c => instructionBound c.ctx.req
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := SameCaller

namespace kzg_batch_inverse

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨u,w,es,run,_,bound,result,_⟩ := local_pair (c:=c.ctx) (d:=c.ctx)
      ⟨rfl,rfl,rfl,rfl⟩ c.resources c.resources rfl
    obtain ⟨out,scheduled,valid,allowed⟩ := realize c env run result
    exact ⟨out,es,scheduled,bound,valid,fun e hit a member =>
      (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨u,w,es,p,q,_,l,r⟩ := local_pair same.1 a.resources b.resources same.2
    obtain ⟨outA,runA,_,_⟩ := realize a envA p l
    obtain ⟨outB,runB,_,_⟩ := realize b envB q r
    exact ⟨outA,outB,es,(es.map profile).sum,⟨runA,rfl⟩,⟨runB,rfl⟩⟩

#print axioms equal
end kzg_batch_inverse
end Crypto.Kzg.BatchInverse.X86_64
