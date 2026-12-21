import Proofs.KzgVerifyBlobKzgProofBatch.X86EncodePair

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs
open Crypto.Baseline (Address BorrowScope Region Authority)
open Crypto.Kzg.FrToBytes.X86_64

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Transcript (Converted)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)
open Crypto.X86_64.Linked (LinkedReplay)

variable {parent : BorrowScope} {base : Address} {l : BlobRow} {p : Placement} {y : Bool}
    {adx : Bool} {rights other : Authority} {s t : Cpu}

open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

def stationary (sc : BorrowScope) : Environment sc where
  memory := fun _ s => s.mem
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps := fun _ _ _ _ => rfl
  permitted := fun _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem serial {Kind : Type} {images : Crypto.X86_64.Linked.Family Kind} {tick : Nat}
    {seen : List Event} (run : LinkedSchedule images rights (stationary parent) tick s seen t) :
    LinkedReplay images rights s seen t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih => exact .step live fetched form observed grants ih

#print axioms serial
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.EncodeArgs
