import Proofs.BlsFpSqrt.ARMStandardPrefixWrites
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpSqrt.ARM64 (chosen failure)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem failed_trace {base : Address} (c : Invocation base) (fail : accepted c.cpu = false) :
    ∃ out events, events.length ≤ instructionBound ∧ LinkedExecution (imageAt base) c.cpu events out ∧
      SerialResult c out ∧ ∀ e ∈ events, ∀ p, (outputArea c.cpu).Contains p → ¬(observedAccessEvent e).writes p := by
  obtain ⟨pre, entry, front⟩ := entered_run c
  have firstN : (pre ++ [instructionObservation powerCall (prepared c.cpu)]).length = 14 := by
    rw [List.length_append, entry.event_count]
    simp only [List.length_cons, List.length_nil]
    decide +kernel
  have self : SamePublic c c := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have shared := power_public self front front
  obtain ⟨u, v, powerEvents, powerCount, powerChild, _, powerFacts, _⟩ :=
    Crypto.BlsFpPow.ARM64.Standard.whole_paired _ _ ⟨shared.stack, shared.input⟩ shared.exponentPointer shared.output shared.exponent shared.link
  have powerSafe := power_no_output c front powerChild
  obtain ⟨s, power, powered⟩ := realize_functional_power c front powerChild powerFacts
  have initial := front.append power
  obtain ⟨t, squareEvents, square, squared, squareSeen⟩ := square_detailed c powered initial
  obtain ⟨squareFront, squareChild, childOut, squareSetupRun, multiplyRun, squareForm⟩ := squareSeen.observed
  have setupSafe := replay_read_only squareSetupRun square_setup_read_only
  have squareSafe := square_no_output c powered multiplyRun
  have squareCount : squareEvents.length = 460 := by
    rw [squareForm, List.length_append, List.length_append, squareSetupRun.event_count, multiplyRun.event_count,
      Crypto.BlsFpMul.ARM64.StandardCall.stepCount]
    rfl
  have afterSquare := initial.append square
  obtain ⟨decisionEvents, decision, result, seen⟩ := body_after_square c powered squared afterSquare
  obtain ⟨scan, scanRun, decisionForm⟩ := seen.observed
  have scanSafe := replay_read_only scanRun compare_read_only
  have decisionCount : decisionEvents.length = 23 := by
    rw [decisionForm, List.length_append, scanRun.event_count]
    simp only [List.length_cons, List.length_nil]
    decide +kernel
  have beforeTail := afterSquare.append decision
  obtain ⟨tailEvents, tailRun, tail⟩ := tail_detailed result beforeTail
  have invalid : Crypto.Poly1305.ARM64.Replay (imageAt base .sqrt) (chosen t) failure tailEvents
      (resultState (chosen t) (accepted c.cpu)) := by
    simpa [branchTail, fail] using tailRun
  have tailSafe := replay_read_only invalid failure_read_only
  have tailCount : tailEvents.length ≤ 17 := by
    rw [tailRun.event_count, branchTail, fail]
    decide +kernel
  refine ⟨_, _, ?_, beforeTail.append tail, serial_result result, ?_⟩
  · simp only [List.length_append, firstN, squareCount, decisionCount, instructionBound,
      Crypto.BlsFpPow.ARM64.Standard.instructionBound] at *
    omega
  · intro e hit p output writing
    simp only [List.mem_append, List.mem_singleton] at hit
    rcases hit with ((((prefixHit | call) | powerHit) | squareHit) | decisionHit) | tailHit
    · exact entry_safe c entry e prefixHit p output writing
    · subst e
      exact instruction_read_only powerCall (by decide +kernel) _ p writing
    · exact powerSafe e powerHit p output writing
    · rw [squareForm] at squareHit
      simp only [List.mem_append, List.mem_singleton] at squareHit
      rcases squareHit with (setupHit | call) | childHit
      · exact setupSafe e setupHit p writing
      · subst e
        exact instruction_read_only squareCall (by decide +kernel) _ p writing
      · exact squareSafe e childHit p output writing
    · rw [decisionForm] at decisionHit
      simp only [List.mem_append, List.mem_singleton] at decisionHit
      rcases decisionHit with scanHit | call
      · exact scanSafe e scanHit p writing
      · subst e
        exact instruction_read_only (.bCond .NE 72#64) (by decide +kernel) _ p writing
    · exact tailSafe e tailHit p writing
end Crypto.BlsFpSqrt.ARM64.Standard
