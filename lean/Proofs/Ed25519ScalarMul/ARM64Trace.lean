import Models.Ed25519ScalarMulImage
import Proofs.Ed25519ScalarMul.ARM64Serial

namespace Crypto.Ed25519.ScalarMul.ARM64

open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters checkPublicTransfer checkPublicFragment public_transfer replay_public)
open Crypto.P256.ModMul.ARM64 (publicArgs publicInstruction public_step)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine)

def program := routineImage Crypto.Ed25519.ScalarMulImage.ARM64.instructions

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem checkedCode : code.length = 224 ∧ checkStraightLine program 0 code = true := by decide +kernel

private theorem splitReplay {img : Arm64.Program} {s out : Arm64.State}
    {frontCode suffix : List Arm64.Instr} {events : List InstructionObservation}
    (run : Replay img s (frontCode ++ suffix) events out) :
    ∃ mid first last, Replay img s frontCode first mid ∧ Replay img mid suffix last out ∧ events = first ++ last := by
  induction frontCode generalizing s events with
  | nil => exact ⟨s, [], events, .nil s run.running, run, rfl⟩
  | cons i rest ih =>
    cases run with
    | step live declared fetched later =>
      obtain ⟨mid, first, last, front, back, trace⟩ := ih later
      exact ⟨mid, _ :: first, last, .step live declared fetched front, back, congrArg (_ :: ·) trace⟩

private def reorderedPublic : List (BitVec 5) := publicArgs ++ [4#5]

private theorem prefixPublic {img : Arm64.Program} {s t outS outT : Arm64.State}
    {eventsS eventsT : List InstructionObservation}
    (runS : Replay img s reorder eventsS outS) (runT : Replay img t reorder eventsT outT)
    (same : PublicRegisters publicArgs s t) : eventsS = eventsT ∧ PublicRegisters publicArgs outS outT := by
  cases runS with
  | step _ _ _ restS =>
    cases runT with
    | step _ _ _ restT =>
      obtain ⟨head, input, flags⟩ := public_transfer (outputs := reorderedPublic)
        (tail := reorder.drop 1) same (by intro impossible; cases impossible) (by decide) restS.running restT.running
      obtain ⟨tail, final⟩ := replay_public restS restT input flags (by decide)
      exact ⟨congrArg₂ List.cons head tail, final.restrict (by intro r hr; simp [reorderedPublic, hr])⟩

private theorem corePublic {img : Arm64.Program} {s t outS outT : Arm64.State}
    {ops : List Arm64.Instr} {eventsS eventsT : List InstructionObservation}
    (runS : Replay img s ops eventsS outS) (runT : Replay img t ops eventsT outT)
    (same : PublicRegisters publicArgs s t) (checked : ops.all publicInstruction = true) :
    eventsS = eventsT ∧ PublicRegisters publicArgs outS outT := by
  induction runS generalizing t outT eventsT with
  | nil => cases runT; exact ⟨rfl, same⟩
  | @step _ _ i _ _ _ _ _ restS ih =>
    cases runT with
    | step _ _ _ restT =>
      simp only [List.all_cons, Bool.and_eq_true] at checked
      obtain ⟨head, after⟩ := public_step _ _ _ same checked.1 restS.running restT.running
      obtain ⟨tail, final⟩ := ih restT after checked.2
      exact ⟨congrArg₂ List.cons head tail, final⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
private theorem coreInstructions : core.all publicInstruction = true := by decide +kernel

set_option maxRecDepth 4096 in
theorem publicTrace {img : Arm64.Program} {s t outS outT : Arm64.State}
    {eventsS eventsT : List InstructionObservation}
    (runS : Replay img s code eventsS outS) (runT : Replay img t code eventsT outT)
    (same : PublicRegisters publicArgs s t) : eventsS = eventsT := by
  unfold code at runS runT
  rw [List.append_assoc] at runS runT
  obtain ⟨inputS, prefixS, restS, firstS, afterS, eventsS⟩ := splitReplay runS
  obtain ⟨inputT, prefixT, restT, firstT, afterT, eventsT⟩ := splitReplay runT
  obtain ⟨equalPrefix, input⟩ := prefixPublic firstS firstT same
  obtain ⟨doneS, coreS, tailS, pathS, endS, restEqS⟩ := splitReplay afterS
  obtain ⟨doneT, coreT, tailT, pathT, endT, restEqT⟩ := splitReplay afterT
  obtain ⟨body, done⟩ := corePublic pathS pathT input coreInstructions
  obtain ⟨tail, _⟩ := replay_public endS endT done (by intro impossible; cases impossible) (by decide)
  rw [eventsS, eventsT, restEqS, restEqT, equalPrefix, body, tail]

end Crypto.Ed25519.ScalarMul.ARM64
