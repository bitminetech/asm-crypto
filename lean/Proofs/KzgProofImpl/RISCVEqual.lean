import Proofs.KzgProofImpl.RISCVCaller
namespace Crypto.Kzg.ProofImpl.RISCV64
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (CPU Access memoryEvent)

set_option maxHeartbeats 1500000
set_option maxRecDepth 24000

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Caller
  Environment := Caller.Environment
  Profile := fun _ => List Access → Nat
  scope := fun c => c.platform.area
  accesses := List.map memoryEvent
  environmentAccess env tick s := env.event tick s
  permittedEnvironment env tick s := env.permitted tick s
  result := Outcome
  stepBound := fun c => instructionBound c.ctx
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic := SameCaller

namespace kzg_proof_impl

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun p => p.1)
  · intro base c env
    obtain ⟨out,_,e,run,_,n,result,_,rights,_⟩ := scheduled_pair c c env env
      ⟨⟨rfl,rfl,rfl⟩,rfl,rfl,rfl⟩
    refine ⟨out,e,run,n,result,?_⟩
    intro observed hit access present
    obtain ⟨a,found,rfl⟩ := List.mem_map.mp present
    exact rights observed hit a found
  · intro base a b ea eb same profile
    obtain ⟨x,y,e,left,right,_⟩ := scheduled_pair a b ea eb same
    exact ⟨x,y,e,(e.map profile).sum,⟨left,rfl⟩,⟨right,rfl⟩⟩

#print axioms equal
end kzg_proof_impl

end Crypto.Kzg.ProofImpl.RISCV64
