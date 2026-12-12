import Proofs.Ed25519Sign.ARM64HashSchedule

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.ARM64.Linked (Operation LinkedSchedule)
open Crypto.Ed25519.PublicKey.ARM64 (linkedInstruction)
open Crypto.SHA512Final.ARM64 (MachineState FramedSchedule)

/-- An instruction may use either the local signer instruction class or the linked child class.
Each step fetches its instruction from the actual scheduled CPU's memory. -/
inductive Schedule {scope : BorrowScope} (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → MachineState → List InstructionObservation → MachineState → Prop where
  | done (tick : Nat) (state : MachineState) : Schedule env tick state [] state
  | step {tick : Nat} {state out : MachineState} {image : Program} {i : Instr} {rest : List InstructionObservation}
      (allowed : Operation i ∨ linkedInstruction i = true)
      (live : (env.advance tick state.cpu).status = .Running)
      (decoded : image.fetch (env.advance tick state.cpu).pc = some i)
      (fetched : image.fetchMem (env.advance tick state.cpu).mem (env.advance tick state.cpu).pc = some i)
      (globals : GlobalTail (execute i (env.advance tick state.cpu)) = GlobalTail (env.advance tick state.cpu))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation i (env.advance tick state.cpu)))
        (env.event tick state.cpu))
      (tail : Schedule env (tick + 1) ⟨execute i (env.advance tick state.cpu), state.fpcr⟩ rest out) :
    Schedule env tick state (instructionObservation i (env.advance tick state.cpu) :: rest) out

theorem Schedule.ofLocal {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {imageKey : Type} {image : imageKey → Program} {tick before events after}
    (path : LinkedSchedule image env tick before events after) (fpcr : BitVec 32) :
    Schedule env tick ⟨before, fpcr⟩ events ⟨after, fpcr⟩ := by
  induction path with
  | nil => exact .done _ _
  | step allowed live listed fetched globals safe _ ih =>
    exact .step (.inl allowed) live listed fetched globals safe ih

theorem Schedule.ofChild {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick before events after} (path : FramedSchedule env tick before events after) :
    Schedule env tick before events after := by
  induction path with
  | nil => exact .done _ _
  | step allowed live listed fetched globals safe _ ih =>
    exact .step (.inr allowed) live listed fetched globals safe ih

theorem Schedule.append {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick before mid after front tail} (path : Schedule env tick before front mid)
    (next : Schedule env (tick + front.length) mid tail after) :
    Schedule env tick before (front ++ tail) after := by
  induction path with
  | done => simpa using next
  | step allowed live listed fetched globals safe _ ih =>
    exact .step allowed live listed fetched globals safe (ih (by
      simp only [List.length_cons] at next
      convert next using 1 <;> omega))

theorem Schedule.preservesFPCR {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick before after events} (path : Schedule env tick before events after) :
    after.fpcr = before.fpcr := by
  induction path with
  | done => rfl
  | step _ _ _ _ _ _ _ ih => exact ih

#print axioms Schedule.ofLocal
#print axioms Schedule.ofChild
#print axioms Schedule.append
#print axioms Schedule.preservesFPCR

end Crypto.Ed25519.Sign.ARM64
