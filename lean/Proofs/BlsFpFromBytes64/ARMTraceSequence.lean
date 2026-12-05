import Proofs.BlsFpFromBytes64.ARMFragments
import Proofs.BlsFpFromBytes64.ARMLoad
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.BlsFpFromBytes64.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.AES128CTR.ARM64 (PublicRegisters publicRegister checkPublicTransfer needsFlags public_transfer)

theorem events_of_replay {image : Arm64.Program} {code : List Arm64.Instr} {s t : Arm64.State}
    {events : List InstructionObservation} (run : Replay image s code events t) :
    events = decodedEvents code s := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => rw [decodedEvents, ih]; rfl

theorem decoded_events_length (code : List Arm64.Instr) (s : Arm64.State) :
    (decodedEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp [decodedEvents, ih]

def nextPublic (known : List (BitVec 5)) (i : Arm64.Instr) : List (BitVec 5) :=
  ([0, 1, 2, 12, 19, 20, 30] : List (BitVec 5)).filter (fun r =>
    ((resultSources i r).map (List.all · (publicRegister known))).getD false)

def checkPublic (known : List (BitVec 5)) : List Arm64.Instr → Bool
  | [] => true
  | i :: tail => checkPublicTransfer known (nextPublic known i) i (needsFlags tail) &&
      checkPublic (nextPublic known i) tail

theorem public_sequence {image : Arm64.Program} {known : List (BitVec 5)} {code : List Arm64.Instr}
    {s t outS outT : Arm64.State} {eventsS eventsT : List InstructionObservation}
    (one : Replay image s code eventsS outS) (two : Replay image t code eventsT outT)
    (same : PublicRegisters known s t) (flags : needsFlags code = true → s.pstate = t.pstate)
    (checked : checkPublic known code = true) : eventsS = eventsT := by
  induction one generalizing t outT eventsT known with
  | nil => cases two; rfl
  | step _ _ _ restS ih =>
    cases two with
    | step _ _ _ restT =>
      simp only [checkPublic, Bool.and_eq_true] at checked
      obtain ⟨first, rest⟩ := checked
      obtain ⟨obs, next, newFlags⟩ :=
        public_transfer same flags first restS.running restT.running
      exact congrArg₂ List.cons obs (ih restT next newFlags rest)

theorem load_pairs_public : checkPublic [20] (pairs 4) = true := by decide +kernel

theorem replay_split {image : Arm64.Program} {first last : List Arm64.Instr} {s t : Arm64.State}
    {events : List InstructionObservation} (run : Replay image s (first ++ last) events t) :
    ∃ a b, Replay image s first a (runDecoded first s) ∧
      Replay image (runDecoded first s) last b t ∧ events = a ++ b := by
  induction first generalizing s events with
  | nil => exact ⟨[], events, .nil _ run.running, run, rfl⟩
  | cons i rest ih =>
    cases run with
    | step live site fetch tail =>
      obtain ⟨_, _, left, right, trace⟩ := ih tail
      exact ⟨_, _, .step live site fetch left, right, congrArg (List.cons (instructionObservation i s)) trace⟩

end Crypto.BlsFpFromBytes64.ARM64
