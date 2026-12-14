import Proofs.BlsG2Double.ARMSerial

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 9000000

namespace Crypto.BlsG2Double.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay call_state)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters instruction_register_frame)

theorem replay_frames {image : Arm64.Program} {s t : Arm64.State} {code : List Arm64.Instr}
    {events : List InstructionObservation} (r : Replay image s code events t)
    (safe : code.all (preservesRegisters protectedRegister) = true) : RegisterFrame protectedRegister s t := by
  induction r with
  | nil => exact RegisterFrame.refl _ _
  | @step s t i tail events _ _ _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at safe
    exact (instruction_register_frame _ s i safe.1).trans (ih safe.2)

private theorem argument_frames (stage : Stage) :
    (arguments stage).all (preservesRegisters protectedRegister) = true := by
  rcases stage with ⟨op, i, a, b⟩
  by_cases unary : callee ⟨op, i, a, b⟩ = .square <;>
    cases a <;> cases b <;> simp only [arguments, unary, if_true, if_false] <;> rfl

theorem stage_frames {base : Word} {s : Arm64.State} {stage : Stage} {offset : Nat}
    {events : List InstructionObservation} (r : StageReplay base stage offset s events) :
    RegisterFrame protectedRegister s (operationOutput base stage offset s) := by
  obtain ⟨_, _, prepare, _, _⟩ := r.fragments
  have before := replay_frames prepare (argument_frames stage)
  have call : RegisterFrame protectedRegister (stateArgs stage s) (entered stage offset s) := by
    unfold entered ARM64.call
    rw [call_state]
    refine ⟨?_,rfl,rfl,rfl⟩
    intro reg known
    have kept : reg.toNat = 18 ∨ 21 ≤ reg.toNat ∧ reg.toNat ≤ 28 := of_decide_eq_true known
    have notLink : reg ≠ 30#5 := by intro h; rw [h] at kept; simp at kept
    simp (config := {decide := true}) [Arm64.State.writeReg64, Arm64.State.readReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.setPC, notLink]
  exact before.trans (call.trans r.frame)

theorem stages_frames {base : Word} {origin s t : Arm64.State} {plan : List (Stage × Nat)}
    {events : List InstructionObservation} (r : StagesReplay base origin plan s events t) :
    RegisterFrame protectedRegister s t := by
  induction r with
  | nil => exact RegisterFrame.refl _ _
  | cons _ _ stage _ ih => exact (stage_frames stage).trans ih

private theorem pc_frame (s : Arm64.State) (p : Word) :
    RegisterFrame protectedRegister s (s.setPC p) := by
  cases s
  exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem branch_frame (s : Arm64.State) :
    RegisterFrame protectedRegister s (execute selectBack s) := by
  rw [loop_execute]
  by_cases h : s.readReg64 .x14 = 0#64
  · rw [if_pos h]
    exact pc_frame s _
  · rw [if_neg h]
    exact pc_frame s _

theorem selection_frames {base : Word} {s : Arm64.State} {n : Nat}
    {events : List InstructionObservation} (r : SelectionRoute base s n events) :
    RegisterFrame protectedRegister s (runDecoded (pairs n) s) := by
  induction r with
  | nil => exact RegisterFrame.refl _ _
  | cons _ step ih =>
    have current := replay_frames step (by decide +kernel)
    rw [pairs, Crypto.Poly1305.ARM64.run_append, Crypto.Poly1305.ARM64.run_append]
    exact (ih.trans current).trans (branch_frame _)

theorem transcript_frame {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (r : Transcript base s t events) : RegisterFrame protectedRegister s t := by
  obtain ⟨_, _, _, _, _, _, _, head, work, _, _, zero, setup, store, leave, _⟩ := r.fragments
  exact (replay_frames head (by decide +kernel)).trans ((stages_frames work).trans
    ((replay_frames zero (by decide +kernel)).trans ((replay_frames setup (by decide +kernel)).trans
      ((selection_frames store).trans (replay_frames leave (by decide +kernel))))))

theorem full_abi {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (facts : ReturnFacts s t) (r : Transcript base s t events) : ModeledCPUABI s t := by
  have kept := transcript_frame r
  refine ⟨?_, facts.stack, kept.vectors, kept.fpsr, kept.threadPointer⟩
  funext i
  change t.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val))) =
    s.readReg64 (.gpr (BitVec.ofNat 5 (18 + i.val)))
  fin_cases i <;> first
    | exact facts.saved 0
    | exact facts.saved 1
    | exact facts.saved 2
    | exact facts.saved 3
    | apply kept.regs; decide

end Crypto.BlsG2Double.ARM64
