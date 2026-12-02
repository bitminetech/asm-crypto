import Proofs.AES128CTR.ARM64Scheduling

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (LinkedOperation)

/-- The target's instruction costs factor through the architectural observations
for the decoded instruction forms admitted by this implementation. -/
structure TimingProfile where
  cost : Arm64.Instr → Arm64.State → Nat
  publicCost : InstructionObservation → Nat
  law : ∀ i s, LinkedOperation i → cost i s = publicCost (instructionObservation i s)

def TimingProfile.traceCost (profile : TimingProfile) (events : List InstructionObservation) : Nat :=
  (events.map profile.publicCost).sum

def instructionUnits : TimingProfile := ⟨fun _ _ => 1, fun _ => 1, fun _ _ _ => rfl⟩

inductive CtrCostedRun (base : BitVec 64) (profile : TimingProfile) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Arm64.State → List InstructionObservation → Arm64.State → Nat → Prop where
  | nil (tick : Nat) (s : Arm64.State) : CtrCostedRun base profile env tick s [] s 0
  | step {tick : Nat} {s out : Arm64.State} {op : Arm64.Instr} {routine : CtrRoutine}
      {rest : List InstructionObservation} {cost : Nat}
      (allowed : LinkedOperation op)
      (running : (env.advance tick s).status = .Running)
      (site : (routine.program base).fetch (env.advance tick s).pc = some op)
      (fetched : (routine.program base).fetchMem (env.advance tick s).mem (env.advance tick s).pc = some op)
      (global : GlobalTail (execute op (env.advance tick s)) = GlobalTail (env.advance tick s))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation op (env.advance tick s))) (env.event tick s))
      (tail : CtrCostedRun base profile env (tick + 1) (execute op (env.advance tick s)) rest out cost) :
      CtrCostedRun base profile env tick s (instructionObservation op (env.advance tick s) :: rest) out
        (profile.cost op (env.advance tick s) + cost)

theorem CtrSchedule.costed {base : BitVec 64} {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick : Nat} {s out : Arm64.State} {events : List InstructionObservation}
    (run : CtrSchedule base env tick s events out) (profile : TimingProfile) :
    CtrCostedRun base profile env tick s events out (profile.traceCost events) := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running site fetched global safe _ tail =>
    simp only [TimingProfile.traceCost, List.map_cons, List.sum_cons, ← profile.law _ _ allowed]
    exact .step allowed running site fetched global safe tail

theorem CtrCostedRun.erase {base : BitVec 64} {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick : Nat} {s out : Arm64.State} {events : List InstructionObservation} {profile : TimingProfile} {cost : Nat}
    (run : CtrCostedRun base profile env tick s events out cost) : CtrSchedule base env tick s events out := by
  induction run with
  | nil => exact .nil _ _
  | step allowed running site fetched global safe _ tail => exact .step allowed running site fetched global safe tail

end Crypto.AES128CTR.ARM64
