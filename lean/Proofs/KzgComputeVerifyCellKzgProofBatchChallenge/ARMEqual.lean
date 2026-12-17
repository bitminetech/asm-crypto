import Proofs.HMACSHA256.BorrowedNative
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMInvocation
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority AccessEvent EnvironmentAccess)
open Iteration (Record record)
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent)

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)

noncomputable def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := fun {_} c => Ambient c.invocation
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {_} c => ownership c.config.buffers (stack c.invocation.cpu) c.config.rom

  accesses e := [observedAccessEvent e]
  environmentAccess env := env.memory.event
  permittedEnvironment env tick state := env.memory.accesses tick state trivial
  result := fun {_} c u => Outcome c.config.variant c.invocation.cpu u
    c.config.buffers c.config.request c.config.rom
  stepBound := fun {_} c => bound c
  scheduled := fun {_} c e f u => Scheduled c e f u
  costed := fun {_} c e cost f u n => Scheduled c e f u ∧ n = (f.map cost).sum
  samePublic := PublicCall

namespace kzg_compute_verify_cell_kzg_proof_batch_challenge

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨f,z,_,done,_⟩ := paired call call env env ⟨rfl,rfl,rfl⟩
    refine ⟨z.cpu,f,⟨z,done.path,rfl⟩,done.bound,done.result,?_⟩
    intro e he a ha
    exact (List.mem_singleton.mp ha).symm ▸ done.safe e he
  · intro base a c envA envB shared cost
    obtain ⟨f,z,t,west,east⟩ := paired a c envA envB shared
    exact ⟨z.cpu,t.cpu,f,(f.map cost).sum,⟨⟨z,west.path,rfl⟩,rfl⟩,⟨⟨t,east.path,rfl⟩,rfl⟩⟩

#print axioms equal
end kzg_compute_verify_cell_kzg_proof_batch_challenge
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
