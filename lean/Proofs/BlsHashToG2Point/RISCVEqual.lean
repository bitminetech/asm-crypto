import Proofs.BlsHashToG2Point.RISCVInvocation

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
namespace Crypto.BlsHashToG2Point.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)

noncomputable def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Stages.Call
  Environment := Stages.Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun p => p.info.sc
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Stages.Call.Result
  stepBound := Stages.Call.bound
  scheduled := Stages.Call.Run
  costed := fun p env profile events out cost => p.Run env events out ∧ cost = (events.map profile).sum
  samePublic := Stages.Call.Same

namespace bls_hash_to_g2_point

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base a env
    obtain ⟨out,_,log,n,run,_,result,_,access,_⟩ := Stages.Call.paired a a env env ⟨rfl,rfl⟩
    refine ⟨out,log,run,n,result,?_⟩
    intro e hit x h
    obtain ⟨item,present,rfl⟩ := List.mem_map.mp h
    exact access e hit item present
  · intro base a b x y same profile
    obtain ⟨u,v,log,_,left,right,_⟩ := Stages.Call.paired a b x y same
    exact ⟨u,v,log,_,⟨left,rfl⟩,⟨right,rfl⟩⟩

end bls_hash_to_g2_point

#print axioms bls_hash_to_g2_point.equal

end Crypto.BlsHashToG2Point.RISCV64
