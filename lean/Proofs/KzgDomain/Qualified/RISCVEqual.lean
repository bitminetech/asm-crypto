import Proofs.KzgDomain.Qualified.RISCVPair
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false

namespace Crypto.Kzg.Domain.Qualified.RISCV64

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (CPU Access memoryEvent)

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := fun {base} c => Environment base c.cpu
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := fun {base} c => Result base c.cpu
  stepBound _ := stepBound
  scheduled := fun {_} c env trace out => SailExecution c env trace out
  costed := fun {_} c env profile trace out cost => SailExecution c env trace out ∧ cost = (trace.map profile).sum
  samePublic := PublicCall

namespace kzg_domain

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base call env
    obtain ⟨trace, out, ran, bound⟩ := executable call env
    obtain ⟨value, safe⟩ := ran.safe
    refine ⟨out, trace, ran.positive, bound, value, fun e he a ha => ?_⟩
    obtain ⟨access, present, rfl⟩ := List.mem_map.mp ha
    exact safe e he access present
  · intro base a b envA envB shared profile
    obtain ⟨trace, outA, outB, left, right⟩ := paired_scheduled envA envB shared
    exact ⟨outA, outB, trace, (trace.map profile).sum, ⟨left.positive, rfl⟩, ⟨right.positive, rfl⟩⟩

#print axioms equal

end kzg_domain
end Crypto.Kzg.Domain.Qualified.RISCV64
