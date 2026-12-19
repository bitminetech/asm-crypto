import Proofs.BlsEthFastAggregateVerify.RISCVInvocation
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace Crypto.BlsEthFastAggregateVerify.RISCV64

open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Baseline
open Crypto.BlsEthFastAggregateVerify.Image
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (CPU Access memoryEvent MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp12Frobenius.RISCV64 (Observation)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

open Stages

noncomputable def specification : BorrowedNative where
  State := CPU
  Event := List Observation
  Call := Stages.Call
  Environment := Stages.Call.Environment
  Profile := fun _ => List Observation → Nat
  scope := fun p => p.info.sc
  accesses := List.map Observation.event
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Stages.Call.Result
  stepBound := Stages.Call.bound
  scheduled := Stages.Call.Run
  costed := fun p env profile events out cost => p.Run env events out ∧ cost = (events.map profile).sum
  samePublic := Stages.Call.Same

namespace bls_eth_fast_aggregate_verify

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base a env
    obtain ⟨out,_,log,n,run,_,result,_,access,_⟩ := Call.paired a a env env ⟨rfl,rfl,⟨rfl,rfl,rfl⟩⟩
    refine ⟨out,log,run,n,result,?_⟩
    intro e hit x h
    obtain ⟨item,present,rfl⟩ := List.mem_map.mp h
    exact access e hit item present
  · intro base a b x y same profile
    obtain ⟨u,v,log,_,left,right,_⟩ := Call.paired a b x y same
    exact ⟨u,v,log,_,⟨left,rfl⟩,⟨right,rfl⟩⟩

end bls_eth_fast_aggregate_verify

#print axioms bls_eth_fast_aggregate_verify.equal

end Crypto.BlsEthFastAggregateVerify.RISCV64
