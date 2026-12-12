import Proofs.Ed25519PointDecode.ARM64FieldFrames
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.Ed25519.PointDecode.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.AES128CTR.ARM64
  (PublicRegisters replay_public needsFlags checkPublicFragment call_observation_public)

theorem FramedReplay.toReplay {image : Program} {s out : FramedCPU} {code : List Instr}
    {events : List InstructionObservation} (run : FramedReplay image s code events out) :
    Replay image s.cpu code events out.cpu := by
  induction run with
  | nil _ live => exact .nil _ live
  | step live declared fetched _ _ ih => exact .step live declared fetched ih

theorem splitReplay {image : Program} {s out : State} {a b : List Instr} {seen : List InstructionObservation}
    (run : Replay image s (a ++ b) seen out) :
    ∃ middle left right, Replay image s a left middle ∧ Replay image middle b right out ∧ seen = left ++ right := by
  induction a generalizing s seen with
  | nil => exact ⟨s, [], seen, .nil s run.running, run, rfl⟩
  | cons op rest ih =>
    cases run with
    | step live declared fetched later =>
      obtain ⟨middle, left, right, prefixRun, tailRun, eq⟩ := ih later
      exact ⟨middle, _, right, .step live declared fetched prefixRun, tailRun, congrArg₂ List.cons rfl eq⟩

theorem dispatcher_public (i : Fin fieldStages.size) {image : Program} {s t outS outT : FramedCPU}
    {a b : List InstructionObservation}
    (orig : FramedReplay image s ((stageAt i).arguments ++ [(stageAt i).callInstruction]) a outS)
    (other : FramedReplay image t ((stageAt i).arguments ++ [(stageAt i).callInstruction]) b outT)
    (pc : s.cpu.pc = t.cpu.pc) (sp : s.cpu.sp = t.cpu.sp) : a = b := by
  have checked : ∀ j : Fin fieldStages.size,
      checkPublicFragment [] (stageAt j).arguments = true ∧ needsFlags (stageAt j).arguments = false := by
    decide +kernel
  obtain ⟨midS, aFront, aBack, aArgs, aCall, aAll⟩ := splitReplay orig.toReplay
  obtain ⟨midT, bFront, bBack, bArgs, bCall, bAll⟩ := splitReplay other.toReplay
  have same : PublicRegisters [] s.cpu t.cpu := ⟨pc, sp, fun _ none => nomatch none⟩
  obtain ⟨front, atCall⟩ := replay_public aArgs bArgs same
    (by rw [(checked i).2]; exact fun f => nomatch f) (checked i).1
  rw [aAll, bAll, front]
  congr 1
  rw [aCall.decoded_events, bCall.decoded_events]
  exact congrArg (fun obs => [obs]) (call_observation_public _ atCall.pc atCall.stack)

end Crypto.Ed25519.PointDecode.ARM64
