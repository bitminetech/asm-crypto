import Proofs.KzgComputeChallenge.Reference
import Proofs.KzgBlobToPoly.ARMEqual
import Proofs.KzgChallenge.ARMEqual
import Proofs.KzgValidateG1.ARMEqual
import Proofs.KzgFrToBytes.ARMEqual

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.ComputeCells (fields)
open EthLib.Cryptography.Kzg (Blob Bytes48)

def inputBlob (s : State) : Blob :=
  Crypto.Kzg.BlobToPoly.ARM64.inputVector (n := 4096) s.mem (s.readReg64 .x0)

variable {base : Address} {c : Crypto.Kzg.BlobToPoly.ARM64.Invocation base} {out : State}

theorem input_eq (count : c.n = 4096) : Crypto.Kzg.BlobToPoly.ARM64.inputs c = fields (inputBlob c.cpu) := by
  unfold Crypto.Kzg.BlobToPoly.ARM64.inputs
  rw [count]
  rfl

theorem parser_status (count : c.n = 4096) (run : Crypto.Kzg.BlobToPoly.ARM64.Result c out) :
    out.readReg64 .x0 = BlobToPoly.status (fields (inputBlob c.cpu)) :=
  run.status.trans (congrArg BlobToPoly.status (input_eq count))

end Crypto.Kzg.ComputeChallenge.ARM64
