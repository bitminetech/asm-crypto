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
      (fetched : image.fetchMem (env.advance tick state.cpu).mem (env.advance tick state.cpu).pc = some i)
      (globals : GlobalTail (execute i (env.advance tick state.cpu)) = GlobalTail (env.advance tick state.cpu))
      (access : CallAccess scope (observedAccessEvent (instructionObservation i (env.advance tick state.cpu))))
      (safe : ¬DataRace (observedAccessEvent (instructionObservation i (env.advance tick state.cpu)))
        (env.event tick state.cpu))
      (tail : Schedule env (tick + 1) ⟨execute i (env.advance tick state.cpu), state.fpcr⟩ rest out) :
    Schedule env tick state (instructionObservation i (env.advance tick state.cpu) :: rest) out

theorem Schedule.ofLocal {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {imageKey : Type} {image : imageKey → Program} {tick before events after}
    (path : LinkedSchedule image env tick before events after)
    (rights : ∀ e ∈ events, CallAccess scope (observedAccessEvent e)) (fpcr : BitVec 32) :
    Schedule env tick ⟨before, fpcr⟩ events ⟨after, fpcr⟩ := by
  induction path with
  | nil => exact .done _ _
  | step allowed live _ fetched globals safe _ ih =>
    exact .step (.inl allowed) live fetched globals (rights _ List.mem_cons_self) safe
      (ih (fun e fit => rights e (List.mem_cons_of_mem _ fit)))

theorem Schedule.ofChild {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick before events after} (path : FramedSchedule env tick before events after)
    (rights : ∀ e ∈ events, CallAccess scope (observedAccessEvent e)) :
    Schedule env tick before events after := by
  induction path with
  | nil => exact .done _ _
  | step allowed live _ fetched globals safe _ ih =>
    exact .step (.inr allowed) live fetched globals (rights _ List.mem_cons_self) safe
      (ih (fun e fit => rights e (List.mem_cons_of_mem _ fit)))

theorem Schedule.append {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick before mid after front tail} (path : Schedule env tick before front mid)
    (next : Schedule env (tick + front.length) mid tail after) :
    Schedule env tick before (front ++ tail) after := by
  induction path with
  | done => simpa using next
  | step allowed live fetched globals access safe _ ih =>
    exact .step allowed live fetched globals access safe (ih (by
      simp only [List.length_cons] at next
      convert next using 1 <;> omega))

theorem Schedule.preservesFPCR {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick before after events} (path : Schedule env tick before events after) :
    after.fpcr = before.fpcr := by
  induction path with
  | done => rfl
  | step _ _ _ _ _ _ _ ih => exact ih

theorem Schedule.accesses {scope : BorrowScope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick before after events} (path : Schedule env tick before events after) :
    ∀ e ∈ events, CallAccess scope (observedAccessEvent e) := by
  induction path with
  | done => simp
  | step _ _ _ _ allowed _ _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | rest
    · exact allowed
    · exact ih e rest

theorem liftCallAccess {parent child : BorrowScope}
    (inside : ∀ p, child.protected p → parent.protected p)
    (exclusive : ∀ p, child.exclusive p → parent.exclusive p)
    {access : AccessEvent} (rights : CallAccess child access) : CallAccess parent access :=
  ⟨fun p h => inside p (rights.1 p h), fun p h => exclusive p (rights.2.1 p h), rights.2.2⟩

#print axioms Schedule.ofLocal
#print axioms Schedule.ofChild
#print axioms Schedule.append
#print axioms Schedule.preservesFPCR

end Crypto.Ed25519.Sign.ARM64
