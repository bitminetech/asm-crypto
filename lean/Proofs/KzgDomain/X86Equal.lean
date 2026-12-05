import Proofs.KzgDomain.X86Pair
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false

namespace Crypto.Kzg.Domain.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.X86_64 (Event ReportedAccess)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := fun {_} c => Environment c.ready
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun {base} c => Result base c.cpu
  stepBound _ := stepBound
  scheduled := fun {_} c env trace out => Scheduled c env trace out
  costed := fun {_} c env profile trace out cost => Scheduled c env trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_domain

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨trace, out, ran, bound⟩ := Invocation.executable call env
    obtain ⟨value, safe⟩ := ran.safe
    exact ⟨out, trace, ran, bound, value, fun item hit access member =>
      (List.mem_singleton.mp member).symm ▸ safe item hit⟩
  · intro base a b envA envB shared profile
    obtain ⟨trace, outA, outB, left, right⟩ := paired_scheduled envA envB shared
    exact ⟨outA, outB, trace, (trace.map profile).sum, ⟨left, rfl⟩, ⟨right, rfl⟩⟩

#print axioms equal

end kzg_domain
end Crypto.Kzg.Domain.X86_64
