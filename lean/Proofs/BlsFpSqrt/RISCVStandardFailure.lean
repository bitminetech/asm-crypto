import Proofs.BlsFpSqrt.RISCVStandardPrefixWrites
namespace Crypto.BlsFpSqrt.RISCV64.Standard
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000
open Crypto.RISCV64 (Addr CPU Reg Access memoryEvent)
open Crypto.Poly1305.RISCV64 (Replay)
open Crypto.BlsFpSqrt.RISCV64 (chosen finish)

theorem failure_paired {base : Addr} (c : Invocation base) (fail : accepted c.cpu = false) :
    ∃ out events, events.length ≤ instructionBound ∧ Native base c.cpu events out ∧ SerialResult c out ∧
      (∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r) ∧
      ∀ e ∈ events, ∀ a ∈ e, ∀ p, (outputArea c.cpu).Contains p → ¬(memoryEvent a).writes p := by
  obtain ⟨front, setup⟩ := power_prelude c
  let child := powerInvocation c setup
  have same : Crypto.BlsFpPow.RISCV64.Standard.SamePublic child child := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, middle, powerCount, path, _, facts, _⟩ := Crypto.BlsFpPow.RISCV64.Standard.paired same
  obtain ⟨s, power, pow, safePower⟩ := restored_balance c setup path facts
  obtain ⟨source, sourcePlace⟩ := code_after c s pow.frame .sqrt
  obtain ⟨squareFront, squareSetup⟩ := square_replay pow source (wrapper_rights c sourcePlace)
  obtain ⟨squareCode, squarePlace⟩ := square_images pow
  obtain ⟨t, squareEvents, square, squared, safeSquare⟩ := square_serial pow
  obtain ⟨decisionCode, decisionPlace⟩ := code_after c t squared.frame .sqrt
  have rights := wrapper_rights c decisionPlace
  obtain ⟨decisionEvents, decision⟩ := decision_replay squared decisionCode rights
  have ready := ready_tail squared
  obtain ⟨code, grant⟩ := decision.keeps_code decisionCode rights
  obtain ⟨tailEvents, tail⟩ := tail_replay ready code grant
  have noTail : ∀ e ∈ tailEvents, ∀ a ∈ e, ∀ p, ¬(memoryEvent a).writes p := by
    have invalid : Replay riscvInstructions base (chosen t) (finish 10) tailEvents
        (finalState (chosen t) (accepted c.cpu)) := by
      simpa [tailProgram, fail] using tail
    exact replay_read_only invalid failure_return_read_only
  have noDecision := replay_read_only decision decision_read_only
  have noSetup := replay_read_only squareSetup square_setup_read_only
  let out := finalState (chosen t) (accepted c.cpu)
  let prefixPath : Native base c.cpu (front ++ (middle ++ [])) s :=
    .block .sqrt (c.image .sqrt) (c.imagePlacement .sqrt) setup (.power power (.done s))
  let squarePath : Native base s (squareFront ++ (squareEvents ++ [])) t :=
    .block .sqrt source sourcePlace squareSetup (.block .multiply squareCode squarePlace square (.done t))
  let tailPath : Native base t ((decisionEvents ++ tailEvents) ++ []) out :=
    .block .sqrt decisionCode decisionPlace (decision.append tail) (.done out)
  refine ⟨out, (front ++ (middle ++ [])) ++ ((squareFront ++ (squareEvents ++ [])) ++ ((decisionEvents ++ tailEvents) ++ [])), ?_,
    prefixPath.append (squarePath.append tailPath), serial_result ready, ?_, ?_⟩
  · have frontBound : front.length ≤ 30 := by rw [setup.event_count]; decide +kernel
    have squareBound : squareFront.length + squareEvents.length ≤ 1000 := by
      rw [squareSetup.event_count, square.event_count]
      decide +kernel
    have tailBound : decisionEvents.length + tailEvents.length ≤ 1000 := by
      rw [decision.event_count, tail.event_count]
      cases h : accepted c.cpu <;> simp [tailProgram, h] <;> decide +kernel
    simp only [List.length_append, List.length_nil, Nat.add_zero, instructionBound]
    omega
  · intro r h
    exact (tail_platform _ tail r h).trans ((decision_platform decision r h).trans
      ((product_platform square r h).trans ((square_platform squareSetup r h).trans
        ((power.platform r h).trans (prefix_platform setup r h)))))
  · intro e hit a member p output wrote
    simp only [List.mem_append, List.not_mem_nil, or_false] at hit
    rcases hit with (h | h) | (h | h) | h | h
    · exact prefix_safe c setup e h a member p output wrote
    · exact safePower e h a member p output wrote
    · exact noSetup e h a member p wrote
    · exact safeSquare e h a member p output wrote
    · exact noDecision e h a member p wrote
    · exact noTail e h a member p wrote
end Crypto.BlsFpSqrt.RISCV64.Standard
