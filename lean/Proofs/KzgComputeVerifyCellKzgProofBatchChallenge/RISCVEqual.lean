import Proofs.HMACSHA256.BorrowedNative
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVInvocation
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority AccessEvent EnvironmentAccess)
open Iteration (Record record)
open Crypto.RISCV64.SailPort
open Crypto.KzgValidateG1.RISCV64 (Event)

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)

noncomputable def specification : BorrowedNative where
  State := CPU
  Event := Event
  Call := Call
  Environment := fun {_} c => Ambient c.invocation
  Profile := fun _ => Event → Nat
  scope := fun {_} c => ownership c.config.buffers (stack c.invocation.cpu) c.config.rom

  accesses := Event.accesses
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun {_} c u => Outcome c.invocation.cpu u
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
    refine ⟨z.cpu,f,scheduled call env done.path,done.bound,done.result,?_⟩
    exact done.safe
  · intro base a c envA envB shared cost
    obtain ⟨f,z,t,west,east⟩ := paired a c envA envB shared
    exact ⟨z.cpu,t.cpu,f,(f.map cost).sum,⟨scheduled a envA west.path,rfl⟩,⟨scheduled c envB east.path,rfl⟩⟩

#print axioms equal
end kzg_compute_verify_cell_kzg_proof_batch_challenge
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
