import Proofs.KzgVerifyBlobKzgProofBatch.ARMEncodeSerial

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

theorem resume {c : Invocation base} {time : Nat} {fp : BitVec 32} {body}
    (run : Nested.Run c (stationary parent) time fp body t) :
    LinkedExecution (imageAt base) c.cpu body t :=
  serial run.path run.result.running

#print axioms resume
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs
