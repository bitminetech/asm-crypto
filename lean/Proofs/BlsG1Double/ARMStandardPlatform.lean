import Proofs.BlsG1Double.ARMStandardSerial

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 9000000

namespace Crypto.BlsG1Double.Standard.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay call_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters instruction_register_frame)

def protectedRegister (r : Nat) : Bool := r == 18

theorem replay_frames {image : Arm64.Program} {s t : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (r : Replay image s code events t)
    (safe : code.all (preservesRegisters protectedRegister) = true) : RegisterFrame protectedRegister s t := by
  induction r with
  | nil => exact RegisterFrame.refl _ _
  | @step s t i tail events _ _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    exact (instruction_register_frame _ s i safe.1).trans (ih safe.2)

private theorem child_frames (op : Operation) :
    (childCode op).all (preservesRegisters protectedRegister) = true := by
  cases op <;> decide +kernel

private theorem argument_frames (stage : Stage) :
    (arguments stage).all (preservesRegisters protectedRegister) = true := by
  rcases stage with ⟨_, _, a,b⟩
  cases a <;> cases b <;> rfl

theorem stage_frames {base : Word} {s : Arm64.State} {stage : Stage} {offset : Nat}
    {events : List InstructionObservation} (r : StageReplay base stage offset s events) :
    RegisterFrame protectedRegister s (childOutput stage offset s) := by
  obtain ⟨_, _, prepare, tail, _⟩ := r.fragments
  have before := replay_frames prepare (argument_frames stage)
  have after := replay_frames tail (child_frames stage.operation)
  have call : RegisterFrame protectedRegister (stateArgs stage s) (entered stage offset s) := by
    unfold entered ARM64.call
    rw [call_state]
    refine ⟨?_,rfl,rfl,rfl⟩
    intro reg known
    have r : reg = 18#5 := BitVec.eq_of_toNat_eq (by simpa [protectedRegister] using known)
    subst reg
    simp (config := {decide := true}) [Arm64.State.writeReg64, Arm64.State.readReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.setPC]
  exact before.trans (call.trans after)

theorem stages_frames {base : Word} {origin s t : Arm64.State} {plan : List (Stage × Nat)}
    {events : List InstructionObservation} (r : StagesReplay base origin plan s events t) :
    RegisterFrame protectedRegister s t := by
  induction r with
  | nil => exact RegisterFrame.refl _ _
  | cons _ _ stage _ ih => exact (stage_frames stage).trans ih

theorem transcript_frame {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (r : Transcript base s t events) : RegisterFrame protectedRegister s t := by
  obtain ⟨_, _, _, _, _, _, _, head, work, _, _, zero, setup, store, leave, _⟩ := r.fragments
  exact (replay_frames head (by decide +kernel)).trans ((stages_frames work).trans
    ((replay_frames zero (by decide +kernel)).trans ((replay_frames setup (by decide +kernel)).trans
      ((replay_frames store (by decide +kernel)).trans (replay_frames leave (by decide +kernel))))))

end Crypto.BlsG1Double.Standard.ARM64
