import Proofs.BlsFpSqrt.ARMStandardPaired
import Proofs.BlsFpSqrt.ARMStandardChildWrites
namespace Crypto.BlsFpSqrt.ARM64.Standard
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay)
open Crypto.BlsFpSqrt.ARM64 (compare failure)

def noStore : Instr → Bool
  | .str .. => false
  | .stp .. => false
  | _ => true

theorem instruction_read_only (op : Instr) (safe : noStore op = true) (s : State) (p : Address) :
    ¬(observedAccessEvent (instructionObservation op s)).writes p := by
  cases op <;> simp_all [noStore, observedAccessEvent, instructionObservation, dataAccesses]

theorem replay_read_only {image : Program} {s t : State} {ops : List Instr}
    {events : List InstructionObservation} (walk : Replay image s ops events t)
    (allowed : ∀ op ∈ ops, noStore op = true) :
    ∀ e ∈ events, ∀ p, ¬(observedAccessEvent e).writes p := by
  induction walk with
  | nil => simp
  | @step before out op rest events live declared fetched later ih =>
    intro e hit p
    rcases List.mem_cons.mp hit with rfl | restHit
    · exact instruction_read_only op (allowed op List.mem_cons_self) before p
    · exact ih (fun x h => allowed x (List.mem_cons_of_mem _ h)) e restHit p

theorem compare_read_only : ∀ op ∈ compare, noStore op = true := by
  decide +kernel

theorem square_setup_read_only : ∀ op ∈ squareSetup, noStore op = true := by
  decide +kernel

theorem failure_read_only : ∀ op ∈ failure, noStore op = true := by
  decide +kernel
end Crypto.BlsFpSqrt.ARM64.Standard
