import Proofs.BlsFp12Frobenius.RISCVPublicTrace
import Proofs.BlsFp2Mul.RISCVEqual

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (CPU Addr Access)

theorem observations_length (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change (observations tail (i.step s)).length + 1 = tail.length + 1
    rw [ih]

private theorem negate_count {base : Addr} {s t : CPU} {ops : List Crypto.Poly1305.RISCV64.Op}
    {events : List (List Access)} (p : Crypto.Poly1305.RISCV64.Replay BlsFpNeg.riscvInstructions base s ops events t) :
    events.length = ops.length := by
  induction p with
  | nil => rfl
  | step _ _ _ ih => simp only [List.length_cons, ih]

private theorem copy_length (s : CPU) (n : Nat) : (copyTrace s n).length = n * copy.length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copyTrace, List.length_append, ih, observations_length, Nat.succ_mul]

def prepareSteps : Nat := addresses.length + copySetup.length + 6 * copy.length + readyNegate.length + 1 +
  BlsFpNeg.RISCV64.program.length

def productSteps : Nat := readyMultiply.length + 1 + BlsFp2Mul.RISCV64.traceCount

theorem prepare_count {base : Addr} {c : Invocation base} {s : CPU} {i : Fin 6} {events}
    (recorded : PrepareTrace c s i events) : events.length = prepareSteps := by
  obtain ⟨a, b, d, child, _, _, rfl⟩ := recorded
  simp only [prepareSteps, List.length_append, observations_length, copy_length, nativeEvents, List.length_map,
    List.length_singleton, negate_count child.full]

theorem product_count {base : Addr} {c : Invocation base} {s : CPU} {i : Fin 6} {events}
    (recorded : ProductTrace c s i events) : events.length = productSteps := by
  obtain ⟨_, inner, _, _, rfl⟩ := recorded
  simp only [productSteps, List.length_append, observations_length, List.length_singleton, nativeEvents, List.length_map,
    BlsFp2Mul.RISCV64.trace_count inner.cpu]

theorem loop_count {base : Addr} {c : Invocation base} {n : Nat} {s : CPU} {events}
    (recorded : LoopTrace c n s events) :
    events.length = capture.length + n * (prepareSteps + productSteps + count.length) := by
  induction recorded with
  | captured => simp only [observations_length, Nat.zero_mul, Nat.add_zero]
  | iteration _ _ _ prep _ mul _ ih =>
    simp only [List.length_append, prepare_count prep, product_count mul, observations_length, ih, Nat.add_mul]
    omega

def traceCount : Nat := capture.length + 6 * (prepareSteps + productSteps + count.length) + leave.length

theorem transcript_count {base : Addr} {c : Invocation base} {events}
    (recorded : Transcript c events) : events.length = traceCount := by
  obtain ⟨s, before, _, run, rfl⟩ := recorded
  rw [List.length_append, loop_count run, observations_length]
  rfl

end Crypto.BlsFp12Frobenius.RISCV64
