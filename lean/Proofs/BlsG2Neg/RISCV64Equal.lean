import Proofs.BlsG2Neg.RISCV64Public
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsG2Neg.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.AES128CTR.RISCV64 (observations_length)

private theorem child_bound (c : Crypto.RISCV64.CPU) :
    (Crypto.BlsFp2Neg.RISCV64.observation c).length = 167 := by
  simp only [Crypto.BlsFp2Neg.RISCV64.observation, List.length_append, observations_length]
  decide +kernel

private theorem Executed.bound {base : Addr} {c : Invocation base} {early mid late : List (List Access)}
    (run : Executed c early mid late) : (early ++ mid ++ late).length ≤ 351 := by
  simp only [List.length_append, run.setup.event_count, run.childEvents, child_bound, run.suffix.event_count]
  decide +kernel

theorem run_call {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out early middle late, Executed c early middle late ∧
      let events := early ++ middle ++ late
      SailExecution c env events out ∧ events.length ≤ 351 ∧ Result c out.1 ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a) := by
  have r := ready_call c
  have finished := callee_returned c r
  obtain ⟨early, middle, late, native⟩ := native_path c r finished
  obtain ⟨out, sail, agreement⟩ := native.scheduled r env
  exact ⟨out, early, middle, late, native, sail, native.bound,
    transport_result agreement (native_result c r finished), native.allowed⟩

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
  stepBound := fun _ => 351
  scheduled := SailExecution
  costed := fun c env profile seen out cost => SailExecution c env seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace bls_g2_neg

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base call env
    obtain ⟨out, e, m, late, _, ran, bound, result, allowed⟩ := run_call call env
    refine ⟨out, e ++ m ++ late, ran, bound, result, ?_⟩
    intro event he access ha
    obtain ⟨native, hn, rfl⟩ := List.mem_map.mp ha
    exact allowed event he native hn
  · intro base lhs rhs envA envB same profile
    obtain ⟨outA, eA, mA, lateA, left, runA, _, _, _⟩ := run_call lhs envA
    obtain ⟨outB, eB, mB, lateB, right, runB, _, _, _⟩ := run_call rhs envB
    have trace := same_trace left right same
    rw [← trace] at runB
    exact ⟨outA, outB, eA ++ mA ++ lateA, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end bls_g2_neg
end Crypto.BlsG2Neg.RISCV64
