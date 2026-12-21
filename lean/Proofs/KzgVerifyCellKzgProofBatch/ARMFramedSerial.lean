import Proofs.KzgVerifyCellKzgProofBatch.ARMResetFlow
import Proofs.KzgVerifyCellKzgProofBatch.ARMInterpolationFlow

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
open Crypto.ARM64.Imported (InstructionObservation)
open Arm64 (State)
open Entrance.Blocks (Path)
open EthLib.Cryptography.Kzg (KZGProof CosetEvals)
open Table (Prefix)
open Validation (rows journal)

variable {ctx : Context} {child : Extension ctx} {s t u w : State} {v : Input} {l : Layout}
    {p : Prefix} {ys : List CosetEvals} {ps : List KZGProof}


open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment)
open Crypto.Kzg.VerifyImpl.ARM64.Stages (Fixed)
open Entrance
local notation "Machine" => Crypto.ARM64.CallFrame.State
variable {e f d : Log} {i : Nat}

open Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.EncodeArgs (stationary)
open Crypto.Baseline (BorrowScope)
theorem framedSerial {I : Type} {image : I → Arm64.Program} {sc : BorrowScope}
    {tick : Nat} {x y : Machine}
    (h : FramedSchedule image (stationary sc) modelStep (modelEnvironment (stationary sc)) tick x e y)
    (live : y.cpu.status = .Running) : LinkedExecution image x.cpu e y.cpu := by
  induction h with
  | nil => exact .nil _ live
  | @cons tick before after out op routine tail ok _ active site fetch _ step _ _ ih =>
    have rest := ih live
    rw [step] at rest
    exact .step (routine := routine) ok active site fetch rest

#print axioms framedSerial
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
