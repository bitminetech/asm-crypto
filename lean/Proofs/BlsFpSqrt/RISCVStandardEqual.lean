import Proofs.BlsFpSqrt.RISCVStandardEqualCore
import Proofs.BlsFpSqrt.RISCVStandardFailure
namespace Crypto.BlsFpSqrt.RISCV64.Standard.bls_fp_sqrt
open Crypto.Baseline
open Crypto.RISCV64 (Addr memoryEvent)

def ScheduledFailure : Prop :=
  ∀ {base : Addr} (c : Invocation base) (env : c.Environment), reference (inputValue c.cpu) = none →
    ∃ out events, SailExecution c env events out ∧ Result c out ∧ events.length ≤ instructionBound ∧
      ∀ e ∈ events, ∀ a ∈ e, ∀ p, (outputArea c.cpu).Contains p → ¬(memoryEvent a).writes p

def requirements : Stateless.Requirements :=
  { specification.requirements with referenceAndSafety := specification.Complete ∧ ScheduledFailure }

theorem equal : Stateless.Equal requirements := by
  refine ⟨⟨core_equal.referenceAndSafety, ?_⟩, core_equal.concurrentExecution,
    core_equal.publicControlAndAddresses, core_equal.permittedDisclosures,
    core_equal.instructionTiming, core_equal.leafAndEffects⟩
  intro base c env no
  have failed : accepted c.cpu = false := by simp [accepted, no]
  obtain ⟨_, events, bound, native, result, platform, footprint⟩ := failure_paired c failed
  obtain ⟨out, scheduled, value, _⟩ := run_scheduled c env native result platform
  exact ⟨out, events, scheduled, value, bound, footprint⟩
#print axioms equal
end Crypto.BlsFpSqrt.RISCV64.Standard.bls_fp_sqrt
