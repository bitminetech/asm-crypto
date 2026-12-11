import Proofs.AES128CTR.X86FrameTrace
import Proofs.BlsFpFromBytes64.X86Fragments
import Proofs.KzgFrFromDigest.X86Trace

namespace Crypto.BlsFpFromBytes64.X86_64


open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Kzg.FrFromDigest.X86_64 (observe wrapperShape)
open Crypto.X86_64.FieldReplay (Replay)

def wrapperTrace (ops : List Instr) (s : Cpu) : List Event := (observe ops s).getD []

theorem replay_observes {base : Val} {rights : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event}
    (run : Replay (Image.wrapper.decoder .baseline) (Image.wrapper.bytes .baseline) base rights s ops events t) :
    observe ops s = some events := by
  induction run with
  | nil => rfl
  | step _ _ _ accessed _ _ ih =>
    rw [observe, accessed, ih]
    rfl

theorem wrapper_trace_eq {base : Val} {rights : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event}
    (run : Replay (Image.wrapper.decoder .baseline) (Image.wrapper.bytes .baseline) base rights s ops events t) :
    events = wrapperTrace ops s := by
  simp only [wrapperTrace, replay_observes run, Option.getD_some]

theorem observed_length {ops : List Instr} {s : Cpu} {events : List Event}
    (witness : observe ops s = some events) :
    events.length = ops.length := by
  induction ops generalizing s events with
  | nil => obtain rfl := Option.some.inj witness; rfl
  | cons i rear ih =>
    cases read : Crypto.BlsFpNeg.X86_64.localAccesses s i with
    | none => simp [observe, read] at witness
    | some data =>
      cases rest : observe rear (step i s) with
      | none => simp [observe, read, rest] at witness
      | some tail =>
        have shape : (s.rip, i, data) :: tail = events := by simpa [observe, read, rest] using witness
        rw [← shape, List.length_cons, ih rest]
        rfl

private theorem scalar_observations {i : Instr} (s : Cpu) (leaf : Crypto.X86_64.ScalarLeaf i) :
    Crypto.BlsFpNeg.X86_64.localAccesses s i = Crypto.AES128CTR.X86_64.ctrAccesses s i := by
  rw [Crypto.AES128CTR.X86_64.ctr_scalar_accesses leaf]
  rcases i with ⟨op, len⟩
  obtain ⟨f, eq⟩ := leaf
  change op = f.op at eq
  subst op
  cases f <;> try rfl
  case count increment sz dst => cases increment <;> rfl

theorem observe_as_ctr (ops : List Instr) (s : Cpu) (checked : ops.all (fun i => (wrapperShape i.op).isSome) = true)
    {events : List Event} (seen : observe ops s = some events) :
    events = Crypto.AES128CTR.X86_64.observations ops s := by
  induction ops generalizing s events with
  | nil => exact (Option.some.inj seen).symm
  | cons i rear ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    obtain ⟨⟨f, shape⟩, _⟩ := Option.isSome_iff_exists.mp checked.1
    have leaf : Crypto.X86_64.ScalarLeaf i := ⟨f, shape⟩
    cases read : Crypto.BlsFpNeg.X86_64.localAccesses s i with
    | none => simp [observe, read] at seen
    | some data =>
      cases rest : observe rear (step i s) with
      | none => simp [observe, read, rest] at seen
      | some tail =>
        have shape : (s.rip, i, data) :: tail = events := by simpa [observe, read, rest] using seen
        rw [← shape, Crypto.AES128CTR.X86_64.observations, ← scalar_observations s leaf, read,
          Option.getD_some, ih _ checked.2 rest]

end Crypto.BlsFpFromBytes64.X86_64
