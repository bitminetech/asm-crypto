import Proofs.BlsFastAggregateVerifyCached.ARMInvocation

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
namespace Crypto.BlsFastAggregateVerifyCached.ARM64
open Stages
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation CPUProjection SameCellsOn observedAccessEvent BorrowEnvironment)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsXmd.ARM64 (Context)

local notation "CPU" => Arm64.State
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule HardwareFPCRFrames modelStep modelEnvironment lift_schedule)
open Crypto.HMACSHA256.ARM64 (acceleratedKeySHAEnvironment)
open Crypto.BlsXmd.ARM64 (Schedule)

open Crypto.ARM64.Imported (projection_read64)
open Crypto.BlsXmd.ARM64 (ProfileABI)
open Crypto.HMACSHA256 (BorrowedNative)
local notation "Machine" => Crypto.ARM64.CallFrame.State

noncomputable def specification : BorrowedNative where
  State := Machine
  Event := InstructionObservation
  Call := Stages.Call
  Environment := Stages.Call.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun p => p.info.sc
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result := Stages.Call.Result
  stepBound := Stages.Call.bound
  scheduled := Stages.Call.Run
  costed := fun p env profile events out cost => p.Run env events out ∧ cost = (events.map profile).sum
  samePublic := Stages.Call.Same

namespace bls_fast_aggregate_verify_cached

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base a env
    obtain ⟨out,_,log,n,run,_,result,_,access,_⟩ := Stages.Call.paired a a env env
      ⟨rfl,rfl,rfl,fun _ _ _ => rfl,fun _ _ _ => ⟨Iff.rfl,Iff.rfl⟩,rfl⟩
    refine ⟨out,log,run,n,result,?_⟩
    intro e hit x h
    obtain rfl := List.mem_singleton.mp h
    exact access e hit
  · intro base a b x y same profile
    obtain ⟨u,v,log,_,left,right,_⟩ := Stages.Call.paired a b x y same
    exact ⟨u,v,log,_,⟨left,rfl⟩,⟨right,rfl⟩⟩

end bls_fast_aggregate_verify_cached

#print axioms bls_fast_aggregate_verify_cached.equal

end Crypto.BlsFastAggregateVerifyCached.ARM64
