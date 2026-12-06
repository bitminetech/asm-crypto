import Proofs.Poly1305.ARM64Replay

namespace Crypto.BlsFpSqrt.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay)

theorem split_replay {image : Program} {s out : State} {tail : List Instr}
    (front : List Instr) {events : List InstructionObservation}
    (walk : Replay image s (front ++ tail) events out) :
    ∃ first later, events = first ++ later ∧
      Replay image s front first (runDecoded front s) ∧
      Replay image (runDecoded front s) tail later out := by
  induction front generalizing s events with
  | nil => exact ⟨[], events, rfl, .nil s walk.running, walk⟩
  | cons i rem ih =>
    cases walk with
    | step live declared fetched next =>
      obtain ⟨first, later, eq, before, after⟩ := ih next
      exact ⟨_, later, congrArg (List.cons _) eq, .step live declared fetched before, after⟩

theorem single_event {image : Program} {s out : State} {op : Instr} {events : List InstructionObservation}
    (walk : Replay image s [op] events out) :
    events = [instructionObservation op s] := by
  cases walk with
  | step _ _ _ next => cases next; rfl

end Crypto.BlsFpSqrt.ARM64
