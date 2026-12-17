import Proofs.HMACSHA256.BorrowedNative
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Invocation
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority AccessEvent EnvironmentAccess)
open Iteration (Record record)
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)

noncomputable def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := fun {_} c => Ambient c.invocation
  Profile := fun _ => Event → Nat
  scope := fun {_} c => ownership c.config.buffers (stack c.invocation.cpu) c.config.rom

  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.memory.event
  permittedEnvironment env := env.memory.permitted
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
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
