import Proofs.BlsFpSqrt.X86StandardPrefixWrites
namespace Crypto.BlsFpSqrt.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.BlsFpSqrt.X86_64 (chosen finish)
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem power_failure {fast : Bool} {base : Val} (c : Invocation fast base) :
    ∃ s events, events.length ≤ 500100 ∧ AfterPower c s events ∧
      ∀ e ∈ events, ∀ p, (outputArea c.cpu).Contains p → ¬(ReportedAccess e.1 e.2.1 e.2.2).writes p := by
  have same : SamePublic c c := ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s, _, rest, count, run, _, value, _⟩ := power_paired same
  let first := publicEvents entry c.cpu ++ [callEvents fast 0 (entered c.cpu)]
  have firstCount : first.length = 13 := by
    unfold first
    rw [List.length_append, Crypto.BlsFpPow.X86_64.observation_count]
    change entry.length + 1 = 13
    decide +kernel
  refine ⟨s, first ++ (rest ++ []), ?_, ⟨.wrapper (prelude_exact c) (.power run (.done s)), powered_value c run value⟩, ?_⟩
  · simp only [List.length_append, firstCount, List.length_nil, Nat.add_zero, powerBound] at *
    omega
  · intro e hit p output writing
    simp only [first, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at hit
    rcases hit with (entry | call) | child
    · exact entry_no_output c e entry p output writing
    · subst e
      exact call_no_output c 0 (entered c.cpu) (prepare c.cpu c.active).stack p output writing
    · exact power_no_output c run e child p output writing

theorem square_failure {fast : Bool} {base : Val} {c : Invocation fast base} {s : Cpu} {before : List Event}
    (prior : AfterPower c s before) :
    ∃ t events, events.length ≤ 10000 ∧ AfterSquare (c := c) s t events ∧
      ∀ e ∈ events, ∀ p, (outputArea c.cpu).Contains p → ¬(ReportedAccess e.1 e.2.1 e.2.2).writes p := by
  let first := publicEvents squareArguments s ++ [callEvents fast 1 (execute squareArguments s)]
  have front : WrapperReplay fast base c.authority s first (squareEntry fast base s) := square_exact prior.value
  have firstSafe : ∀ e ∈ first, ∀ p, (outputArea c.cpu).Contains p → ¬(ReportedAccess e.1 e.2.1 e.2.2).writes p := by
    intro e hit p output writing
    simp only [first, List.mem_append, List.mem_singleton] at hit
    rcases hit with setup | call
    · exact events_read_only squareArguments s square_read_only e setup p writing
    · subst e
      exact call_no_output c 1 _ ((square_prepare s prior.value.live).stack.trans prior.value.stack) p output writing
  cases fast with
  | false =>
    have code : Crypto.BlsFpMul.X86_64.StandardCall.loaded (multiplyAt false base) (squareEntry false base s) := by
      simpa [imageInstructions, Crypto.X86_64.FieldReplay.loaded, Crypto.BlsFpMul.X86_64.StandardCall.loaded] using square_image prior.value
    obtain ⟨t, child, _, run, result⟩ := square_run prior.value
    have count : (first ++ (child ++ [])).length ≤ 10000 := by
      simp only [first, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero,
        Crypto.BlsFpPow.X86_64.observation_count, product_count run]
      decide +kernel
    refine ⟨t, first ++ (child ++ []), count, ⟨.wrapper front (.baseline rfl (square_authority_parent prior.value) (by exact ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩) run (.done t)), square_done prior.value code result⟩, ?_⟩
    intro e hit p output writing
    simp only [List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with a | b
    · exact firstSafe e a p output writing
    · exact square_no_output prior.value run e b p output writing
  | true =>
    have code : Crypto.BlsFpMul.X86_64.ADX.loaded (multiplyAt true base) (squareEntry true base s) := by
      simpa [imageInstructions, Crypto.X86_64.FieldReplay.loaded, Crypto.BlsFpMul.X86_64.ADX.loaded] using square_image prior.value
    obtain ⟨t, child, _, run, result⟩ := square_adx_run prior.value
    have count : (first ++ (child ++ [])).length ≤ 10000 := by
      simp only [first, List.length_append, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_zero,
        Crypto.BlsFpPow.X86_64.observation_count, product_adx_count run]
      decide +kernel
    refine ⟨t, first ++ (child ++ []), count, ⟨.wrapper front (.accelerated rfl (square_adx_authority_parent prior.value) (by exact ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩) run (.done t)), square_adx_done prior.value code result⟩, ?_⟩
    intro e hit p output writing
    simp only [List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with a | b
    · exact firstSafe e a p output writing
    · exact square_adx_no_output prior.value run e b p output writing

theorem failed_trace {fast : Bool} {base : Val} (c : Invocation fast base) (failed : accepted c.cpu = false) :
    ∃ out events, events.length ≤ instructionBound ∧ Native c c.cpu events out ∧ SerialResult c out ∧
      ∀ e ∈ events, ∀ p, (outputArea c.cpu).Contains p → ¬(ReportedAccess e.1 e.2.1 e.2.2).writes p := by
  obtain ⟨s, powerEvents, powerCount, power, powerSafe⟩ := power_failure c
  obtain ⟨t, squareEvents, squareCount, square, squareSafe⟩ := square_failure power
  have decision := decision_exact square.value (squared_image square.value)
  have ready := ready_tail square.value decision.2
  have code := decision.1.keeps_code (c.codeRights .sqrt) (squared_image square.value)
  have tail := tail_exact ready code
  let endEvents := publicEvents decisionProgram t ++ publicEvents (tailProgram (accepted c.cpu)) (chosen t) ++ []
  have count : endEvents.length ≤ 1000 := tail_count t (accepted c.cpu)
  have path : Native c t endEvents (finalState (chosen t) (accepted c.cpu)) := .wrapper (decision.1.append tail) (.done _)
  refine ⟨_, powerEvents ++ (squareEvents ++ endEvents), ?_, power.path.append (square.path.append path), serial_result ready, ?_⟩
  · simp only [List.length_append, instructionBound]
    omega
  · intro e hit p output writing
    simp only [List.mem_append] at hit
    rcases hit with powerHit | squareHit | endHit
    · exact powerSafe e powerHit p output writing
    · exact squareSafe e squareHit p output writing
    · simp only [endEvents, List.mem_append, List.not_mem_nil, or_false] at endHit
      rcases endHit with scan | tailHit
      · exact events_read_only decisionProgram t decision_read_only e scan p writing
      · rw [tailProgram, failed] at tailHit
        exact events_read_only (finish 10) (chosen t) failure_read_only e tailHit p writing
end Crypto.BlsFpSqrt.X86_64.Standard
