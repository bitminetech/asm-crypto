import Proofs.KzgVerifyBlobKzgProofBatch.ARMLinearPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.CombinationSchedule
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open LinearArgs (ops offset call Layout launch written)
open Weights (Header Frame Inputs Output)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.G1Lincomb.ARM64 (Rom request instructionBound)

open Combination (Call)

variable {ctx : Context} {rom : Rom} {l : Linear} {r : Region} {n : Nat}
    {s t : State} {e : Events} {a : Batch}

open Crypto.Kzg.G1Lincomb.ARM64 (programs)
open Crypto.ARM64.Linked (LinkedExecution)

theorem execute (site : LinearStage.Site ctx rom l r n s) (run : Combination.Run site.child a e t) :
    LinkedExecution (programs (LinearStage.target ctx l)) site.cpu e t := by
  rw [← site.state.1]
  exact run.path

#print axioms execute
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.CombinationSchedule
