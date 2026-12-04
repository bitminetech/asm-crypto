import Proofs.BlsG1Neg.RISCV64Public
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG1Neg.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)

def specification : BorrowedNative where
  State := EndState
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env tick s := env.event tick s.1
  permittedEnvironment env tick s := env.permitted tick s.1
  result := fun c out => Result c out.1
  stepBound := fun _ => 180
  scheduled := SailExecution
  costed := fun c env profile seen out cost => SailExecution c env seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace bls_g1_neg

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base call env
    obtain ⟨out, e, a, b, d, late, _, ran, bound, result, allowed⟩ := run_call call env
    refine ⟨out, e ++ ((a ++ b) ++ d) ++ late, ran, bound, result, ?_⟩
    intro event he access ha
    obtain ⟨native, hn, rfl⟩ := List.mem_map.mp ha
    exact allowed event he native hn
  · intro base lhs rhs envA envB same profile
    obtain ⟨outA, eA, aA, bA, dA, lateA, left, runA, _, _, _⟩ := run_call lhs envA
    obtain ⟨outB, eB, aB, bB, dB, lateB, right, runB, _, _, _⟩ := run_call rhs envB
    have trace := same_trace left right same
    rw [← trace] at runB
    exact ⟨outA, outB, eA ++ ((aA ++ bA) ++ dA) ++ lateA, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_g1_neg
end Crypto.BlsG1Neg.RISCV64
