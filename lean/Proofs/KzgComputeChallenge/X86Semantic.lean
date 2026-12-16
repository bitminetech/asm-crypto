import Proofs.KzgComputeChallenge.Reference
import Proofs.KzgBlobToPoly.X86Equal
import Proofs.KzgChallenge.X86Equal
import Proofs.KzgValidateG1.X86Equal
import Proofs.KzgFrToBytes.X86Equal

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeChallenge.X86_64

open X86 (Cpu)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.ComputeCells (fields)
open EthLib.Cryptography.Kzg (Blob Bytes48)

def inputBlob (s : Cpu) : Blob :=
  Crypto.Kzg.BlobToPoly.X86_64.inputVector (n := 4096) s.mem (s.regs.get .rdi)

variable {base : Address} {c : Crypto.Kzg.BlobToPoly.X86_64.Invocation base} {out : Cpu}

theorem input_eq (count : c.n = 4096) : Crypto.Kzg.BlobToPoly.X86_64.inputs c = fields (inputBlob c.cpu) := by
  unfold Crypto.Kzg.BlobToPoly.X86_64.inputs
  rw [count]
  rfl

theorem parser_status (count : c.n = 4096) (run : Crypto.Kzg.BlobToPoly.X86_64.Result c out) :
    out.regs.get .rax = BlobToPoly.status (fields (inputBlob c.cpu)) :=
  run.status.trans (congrArg BlobToPoly.status (input_eq count))

end Crypto.Kzg.ComputeChallenge.X86_64
