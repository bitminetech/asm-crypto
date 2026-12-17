import Proofs.KzgComputeBlobKzgProof.Reference
import Proofs.KzgBlobToPoly.ARMEqual
import Proofs.KzgComputeCells.ARMSemantic
import Proofs.KzgComputeBlobKzgProof.Storage

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.Fft (cells Canonical)
open Crypto.Kzg.FrInverse (decodeValue)
open EthLib.Cryptography.Kzg (Blob blobToPolynomial)
open EthLib.Base.ByteOrder (toLE)

export Crypto.Kzg.ComputeCells.ARM64 (inputBlob input_eq parser_status read_polynomial)
open Crypto.Kzg.ComputeCells (fields)
open EthLib.Cryptography.Kzg (TrustedSetup)
variable {base : Address} {c : Crypto.Kzg.BlobToPoly.ARM64.Invocation base} {out : State}

open Crypto.Kzg.BlobToKzgCommitment (values_array)

theorem polynomial {b : Buffers} (count : c.n = 4096)
    (pointer : c.cpu.readReg64 .x2 = b.poly.base)
    (run : Crypto.Kzg.BlobToPoly.ARM64.Result c out)
    (ok : out.readReg64 .x0 = 0) :
    Parsed b (inputBlob c.cpu) out.mem := by
  have area : BlobToPoly.valuesArea (c.cpu.readReg64 .x2) 4096 = b.poly := by
    rw [pointer]
    rfl
  have h := read_polynomial count run ok
  dsimp only at h
  rw [area,values_array] at h
  exact ⟨h.1,h.2⟩

theorem invalid_blob {z : Vector UInt8 48} (valid : Crypto.KzgValidateG1.status z = 0) {st : TrustedSetup} {size : Nat} (fit : required ≤ size)
    (count : c.n = 4096) (run : Crypto.Kzg.BlobToPoly.ARM64.Result c out)
    (bad : out.readReg64 .x0 ≠ 0) :
    reference size st (inputBlob c.cpu) z = (10,none) := by
  exact rejected fit valid (by rw [← parser_status count run]; exact bad)

#print axioms polynomial
#print axioms invalid_blob
end Crypto.Kzg.ComputeBlobKzgProof.ARM64
