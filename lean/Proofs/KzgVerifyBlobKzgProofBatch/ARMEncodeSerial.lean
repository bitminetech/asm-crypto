import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodePair

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs
open Crypto.Baseline (Address BorrowScope Region Authority)
open Crypto.Kzg.FrToBytes.ARM64

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Transcript (Converted)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)
open Crypto.ARM64.Linked (LinkedExecution)

variable {parent : BorrowScope} {base : Address} {l : BlobRow} {p : Placement} {y : Bool}
    {s t : State}

open Crypto.ARM64.Linked (LinkedSchedule)

def stationary (scope : BorrowScope) : BorrowEnvironment scope (fun _ => True) where
  advance := fun _ s => s
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  cpu := fun _ _ => rfl
  cells := fun _ _ _ _ _ => rfl
  accesses := fun _ _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem serial {Kind : Type} {images : Kind → Arm64.Program} {tick : Nat}
    {seen : List InstructionObservation}
    (run : LinkedSchedule images (stationary parent) tick s seen t)
    (running : t.status = .Running) : LinkedExecution images s seen t := by
  induction run with
  | nil => exact .nil _ running
  | step allowed live site fetch _ _ _ ih => exact .step allowed live site fetch (ih running)

#print axioms serial
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs
