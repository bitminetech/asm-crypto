import Proofs.X25519.X86CallReplay
import Proofs.X25519Invert.X86PublicBoundary

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (publicEvents)

theorem work_event_count {base : Val} {a : Authority} {s out : Cpu} {job : Work} {events : List Event}
    (run : WorkReplay base a job s events out) : events.length ≤ 250 := by
  cases job with
  | add => rw [Crypto.X25519.Add.X86_64.Replay.event_count run]; exact (show Crypto.X25519.Add.X86_64.program.length ≤ 250 by decide +kernel)
  | sub => rw [Crypto.X25519.Add.X86_64.Replay.event_count run]; exact (show Crypto.Curve25519Sub.X86_64.program.length ≤ 250 by decide +kernel)
  | mul => rw [Crypto.Poly1305.X86_64.Replay.event_count run]; exact (show Crypto.X25519.Mul.X86_64.program.length ≤ 250 by decide +kernel)
  | scale => rw [Crypto.Poly1305.X86_64.Replay.event_count run]; exact (show Crypto.X25519.MulA24.X86_64.program.length ≤ 250 by decide +kernel)

theorem observed_count (prog : List Instr) (s : Cpu) : (publicEvents prog s).length = prog.length := by
  induction prog generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [publicEvents, List.length_cons, ih]

theorem invocation_event_count (site : Fin 24) (s : Cpu) :
    (invocationEvents site s).length ≤ 6 := by
  unfold invocationEvents
  simp only [List.length_append, observed_count, List.length_cons, List.length_nil]
  exact (show ∀ site : Fin 24, (prepare (argumentsAt site)).length + 1 ≤ 6 by decide +kernel) site

theorem swap_event_count {base : Val} {a : Authority} {i : Fin 24} {s out : Cpu} {events : List Event}
    (run : Crypto.Poly1305.X86_64.Replay Crypto.X25519Cswap.X86_64.instructions (swapAddress base) a
      (called i s) Crypto.X25519Cswap.X86_64.code events out) :
    events.length ≤ 56 := by
  rw [Crypto.Poly1305.X86_64.Replay.event_count run]
  decide +kernel

namespace InverseCount

open Crypto.X25519.Invert.X86_64
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Poly1305.X86_64 (callerEnter)

private theorem product_count (site : CallSite) (s : Cpu) : (site.events s).length = 156 := by
  unfold CallSite.events
  simp only [List.length_append, List.length_cons, observed_count]
  cases site <;> decide +kernel

private theorem round_count (s : Cpu) (i : Fin 255) : (roundEvents s i).length ≤ 322 := by
  unfold roundEvents afterProductsEvents afterSquareEvents
  cases bit : Crypto.X25519.Invert.exponent.testBit i.val <;>
    simp only [Bool.false_eq_true, if_false, if_true, List.length_append, List.length_nil,
      observed_count, product_count] <;> decide +kernel

private theorem loop_count (n : Nat) (fits : n < 255) (s : Cpu) :
    (loopEvents n fits s).length ≤ 322 * (n + 1) := by
  induction n generalizing s with
  | zero => exact round_count s ⟨0, fits⟩
  | succ n ih =>
    rw [loopEvents, List.length_append]
    have one := round_count s ⟨n + 1, fits⟩
    have rest := ih (by omega) (runRound s ⟨n + 1, fits⟩)
    omega

theorem full_count (s : Cpu) : (boundaryEvents s).length ≤ 83000 := by
  have loop := loop_count 254 (by decide) (entryHead s)
  have prologue : (callerEnter 72#64 4).length = 7 := by decide +kernel
  have prep : entryBody.length = 14 := by decide +kernel
  have finish : finishBody.length = 8 := by decide +kernel
  have epilogue : (returnCode 72#64 4).length = 8 := by decide +kernel
  unfold boundaryEvents entryEvents
  simp only [List.length_append, observed_count, prologue, prep, finish, epilogue]
  omega

end InverseCount
end Crypto.X25519.Ladder.X86_64
