import Proofs.BlsFpPow.X86StandardPublicTail

namespace Crypto.BlsFpPow.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess)
open Crypto.BlsFpPow.X86_64.Standard.StandardCall (ReadSame read_words_eq)

theorem scheduled_value {accelerated : Bool} {base : Val} (c : Invocation accelerated base)
    (env : Environment (scope accelerated base c.cpu))
    {out : Cpu} {events : List Event} (path : Native accelerated base c.authority c.cpu events out)
    (result : Result c out) :
    ∃ actual, LinkedSchedule accelerated base c.authority env 0 c.cpu events actual ∧ Result c actual ∧
      ∀ event ∈ events, CallAccess (scope accelerated base c.cpu) (ReportedAccess event.1 event.2.1 event.2.2) := by
  have baseline : accelerated = false → ∀ j < Crypto.Keccak256.byteLength Crypto.BlsFpMul.Standard.x86Instructions,
      (scope accelerated base c.cpu).protected (calleeBase false base + BitVec.ofNat 64 j) := by
    intro h j bound
    subst accelerated
    exact c.callee_held j bound
  have adx : accelerated = true → ∀ j < Crypto.Keccak256.byteLength Crypto.BlsFpMul.Standard.x86ADXInstructions,
      (scope accelerated base c.cpu).protected (calleeBase true base + BitVec.ofNat 64 j) := by
    intro h j bound
    subst accelerated
    exact c.callee_held j bound
  obtain ⟨mem, execution, held⟩ := path.scheduled env c.permissions c.wrapper_held baseline adx 0 c.cpu.mem
    (fun _ _ => rfl)
  let actual := {out with mem := mem}
  have outputBytes : Result c actual := by
    have outputSame : ReadSame actual.mem out.mem (outputArea c.cpu) := fun p h => held p (.inr (.inr h))
    have value := read_words_eq outputSame c.outputExtent (by change 48 ≤ 48; decide)
    refine ⟨?_, result.status, result.pc, result.stack, result.live, result.saves, result.platform, ?_⟩
    · unfold resultBytes
      rw [value]
      exact result.value
    · intro p inside fixed
      exact (held p inside).trans (result.frame p inside fixed)
  exact ⟨actual, execution, outputBytes, path.borrowed c.permissions⟩

end Crypto.BlsFpPow.X86_64.Standard
