import Proofs.KzgBlobToPoly.ARMProgress

set_option autoImplicit false

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrFromBytes (parse)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

def platformRegisters (i : Nat) : Bool := i == 18

theorem Iteration.platform {base : Word} {c : Invocation base} {s out : State} {i : Nat}
    {events : List InstructionObservation} (step : Iteration c s out i events) :
    RegisterFrame platformRegisters s out := by
  refine ⟨?_, step.vectors, step.fpsr, step.tls⟩
  intro r keep
  have x18 : r = 18#5 := by
    apply BitVec.eq_of_toNat_eq
    simpa [platformRegisters, beq_iff_eq] using keep
  subst r
  exact step.platformRegister

private theorem branch_platform (s : State) : RegisterFrame platformRegisters s (checkedStatus s) :=
  decoded_register_frame _ [testStatus] s (by decide +kernel)

private theorem resume_platform (s : State) : RegisterFrame platformRegisters s (nextState s) :=
  (branch_platform s).trans (decoded_register_frame _ increment _ (by decide +kernel))

private theorem success_platform (s : State) : RegisterFrame platformRegisters s (clearedStatus (tested s)) :=
  (decoded_register_frame _ testIndex s (by decide +kernel)).trans
    (decoded_register_frame _ [success] _ (by decide +kernel))

structure LoopResult {base : Word} (c : Invocation base) (s out : State) (i : Nat)
    (events : List InstructionObservation) : Prop where
  path : LinkedExecution (imageAt base) s events out
  exit : ExitPoint c out
  budget : events.length ≤ 264 * (c.n - i) + 3
  status : out.readReg64 .x0 = BlobToPoly.status (inputs c)
  output : Progress c out (outputs c).length
  platform : RegisterFrame platformRegisters s out

private theorem complete_status {base : Word} (c : Invocation base)
    (all : (outputs c).length = c.n) : BlobToPoly.status (inputs c) = 0 := by
  unfold BlobToPoly.status
  rw [inputs_length]
  exact if_pos all

private theorem incomplete_status {base : Word} (c : Invocation base)
    (notAll : (outputs c).length < c.n) : BlobToPoly.status (inputs c) = 10 := by
  unfold BlobToPoly.status
  rw [inputs_length]
  exact if_neg (ne_of_lt notAll)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem loop {base : Word} (c : Invocation base) {s : State} {i : Nat}
    (point : Cursor c s i) (progress : Progress c s i) (validSoFar : i ≤ (outputs c).length) :
    ∃ out events, LoopResult c s out i events := by
  induction fuel : (outputs c).length - i generalizing s i with
  | zero =>
    have firstBad : i = (outputs c).length := by omega
    by_cases complete : i = c.n
    · have lastPoint : Cursor c s c.n := complete ▸ point
      obtain ⟨events, bound, ran, done, status, memory, _⟩ := exit_on_success lastPoint progress.resources
      have finalProgress := progress.with_memory memory
      refine ⟨_, _, ran, done, ?_, status.trans (complete_status c (firstBad.symm.trans complete)).symm, ?_, success_platform _⟩
      · rw [bound]
        omega
      · exact firstBad ▸ finalProgress
    · have hi : i < c.n := by have := outputs_bounded c; omega
      obtain ⟨bad, events, step⟩ := iteration point hi progress.resources
      have rejected := progress.reject step firstBad hi
      have parsed := (congrArg parse (input_preserved hi progress.keptInput)).trans (parse_rejects c firstBad hi)
      have code : bad.readReg64 .x0 = 10 := by
        rw [step.status, Crypto.Kzg.FrFromBytes.status, parsed]
        rfl
      obtain ⟨last, lastLen, ran, done, status, memory, _⟩ := exit_on_reject point step
        (rejected.resources.loaded .wrapper) code
      have held := rejected.with_memory memory
      refine ⟨_, _, step.path.append ran, done, ?_,
        status.trans (incomplete_status c (by omega)).symm, firstBad ▸ held,
        step.platform.trans (branch_platform _)⟩
      · rw [List.length_append, lastLen]
        have stepBudget := step.bounded
        omega
  | succ more ih =>
    have inside : i < (outputs c).length := by omega
    have hi := Nat.lt_of_lt_of_le inside (outputs_bounded c)
    obtain ⟨accepted, events, step⟩ := iteration point hi progress.resources
    have updated := progress.accept step inside
    have parsed := (congrArg parse (input_preserved hi progress.keptInput)).trans (parse_accepts c inside)
    rw [getElem?_pos (outputs c) i inside] at parsed
    have ok : accepted.readReg64 .x0 = 0 := by
      rw [step.status, Crypto.Kzg.FrFromBytes.status, parsed]
      rfl
    obtain ⟨jump, jumpLen, latch, next, memory, _⟩ := resume point step (updated.resources.loaded .wrapper) ok
    obtain ⟨out, final, tail⟩ := ih next (updated.with_memory memory) (by omega) (by omega)
    refine ⟨out, _, (step.path.append latch).append tail.path, tail.exit, ?_, tail.status, tail.output,
      (step.platform.trans (resume_platform _)).trans tail.platform⟩
    rw [List.length_append, List.length_append, jumpLen]
    have stepBudget := step.bounded
    have restBudget := tail.budget
    omega

end Crypto.Kzg.BlobToPoly.ARM64
