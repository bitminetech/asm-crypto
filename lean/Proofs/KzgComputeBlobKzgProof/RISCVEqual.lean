import Proofs.KzgComputeBlobKzgProof.RISCVPaired
import Proofs.HMACSHA256.BorrowedNative
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)

structure Call (base : Addr) where
  cpu : CPU
  size : Nat
  rom : Region → Prop
  st : EthLib.Cryptography.Kzg.TrustedSetup
  variant : HashImage
  ready : Invocation rom base cpu size
  conditions : Conditions variant ready st

def PublicCall {base : Addr} (a b : Call base) :=
  a.size = b.size ∧ a.rom = b.rom ∧ a.variant = b.variant ∧ Public a.cpu b.cpu a.size

noncomputable def specification : BorrowedNative where
  State := CPU
  Event := Crypto.KzgValidateG1.RISCV64.Event
  Call := Call
  Environment := fun {base} c => Environment c.rom base c.cpu c.size
  Profile := fun _ => Crypto.KzgValidateG1.RISCV64.Event → Nat
  scope := fun {base} c => scope c.rom base c.cpu c.size
  accesses := Crypto.KzgValidateG1.RISCV64.Event.accesses
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun {_} c => Result c.ready c.st
  stepBound := fun {_} c => stepBound c.variant c.ready
  scheduled := fun {_} c env trace out => Execution c.variant c.ready env trace out
  costed := fun {_} c env profile trace out cost =>
    Execution c.variant c.ready env trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_compute_blob_kzg_proof

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨trace,out,_,done,_⟩ := paired call.ready call.ready
      env env call.conditions call.conditions ⟨rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨out,trace,done.path,done.bound,done.result,done.allowed⟩
  · intro base a b envA envB shared cost
    change PublicCall a b at shared
    cases a with
    | mk s size rom st i c l =>
      cases b with
      | mk t n other setup j d r =>
        obtain ⟨eq,fixed,variant,same⟩ := shared
        change size = n at eq
        change rom = other at fixed
        change i = j at variant
        subst n
        subst other
        subst j
        obtain ⟨trace,x,y,west,east⟩ :=
          paired c d envA envB l r same
        exact ⟨x,y,trace,(trace.map cost).sum,⟨west.path,rfl⟩,⟨east.path,rfl⟩⟩

#print axioms equal
end kzg_compute_blob_kzg_proof

end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
