import Proofs.KzgComputeChallenge.Reference
import Proofs.KzgBlobToPoly.RISCVEqual
import Proofs.KzgChallenge.RISCVEqual
import Proofs.KzgValidateG1.RISCVEqual
import Proofs.KzgFrToBytes.RISCVEqual

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.ComputeCells (fields)
open EthLib.Cryptography.Kzg (Blob Bytes48)

def inputBlob (s : CPU) : Blob :=
  Crypto.Kzg.BlobToPoly.RISCV64.inputVector (n := 4096) s.mem (s.reg 10#5)

variable {base : Address} {c : Crypto.Kzg.BlobToPoly.RISCV64.Invocation base} {out : CPU}

theorem input_eq (count : c.n = 4096) : Crypto.Kzg.BlobToPoly.RISCV64.inputs c = fields (inputBlob c.cpu) := by
  unfold Crypto.Kzg.BlobToPoly.RISCV64.inputs
  rw [count]
  rfl

theorem parser_status (count : c.n = 4096) (run : Crypto.Kzg.BlobToPoly.RISCV64.Result c out) :
    out.reg 10#5 = BlobToPoly.status (fields (inputBlob c.cpu)) :=
  run.status.trans (congrArg BlobToPoly.status (input_eq count))

end Crypto.Kzg.ComputeChallenge.RISCV64
