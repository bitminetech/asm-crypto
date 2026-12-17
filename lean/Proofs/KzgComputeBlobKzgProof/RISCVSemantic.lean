import Proofs.KzgComputeBlobKzgProof.Reference
import Proofs.KzgBlobToPoly.RISCVEqual
import Proofs.KzgComputeCells.RISCVSemantic
import Proofs.KzgComputeBlobKzgProof.Storage

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeBlobKzgProof.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.Fft (cells Canonical)
open Crypto.Kzg.FrInverse (decodeValue)
open EthLib.Cryptography.Kzg (Blob blobToPolynomial)
open EthLib.Base.ByteOrder (toLE)

export Crypto.Kzg.ComputeCells.RISCV64 (inputBlob input_eq parser_status read_polynomial)
open Crypto.Kzg.ComputeCells (fields)
open EthLib.Cryptography.Kzg (TrustedSetup)
variable {base : Address} {c : Crypto.Kzg.BlobToPoly.RISCV64.Invocation base} {out : CPU}

open Crypto.Kzg.BlobToKzgCommitment (values_array)

theorem polynomial {b : Buffers} (count : c.n = 4096)
    (pointer : c.cpu.reg 12#5 = b.poly.base)
    (run : Crypto.Kzg.BlobToPoly.RISCV64.Result c out)
    (ok : out.reg 10#5 = 0) :
    Parsed b (inputBlob c.cpu) out.mem := by
  have area : BlobToPoly.valuesArea (c.cpu.reg 12#5) 4096 = b.poly := by
    rw [pointer]
    rfl
  have h := read_polynomial count run ok
  dsimp only at h
  rw [area,values_array] at h
  exact ⟨h.1,h.2⟩

theorem invalid_blob {z : Vector UInt8 48} (valid : Crypto.KzgValidateG1.status z = 0) {st : TrustedSetup} {size : Nat} (fit : required ≤ size)
    (count : c.n = 4096) (run : Crypto.Kzg.BlobToPoly.RISCV64.Result c out)
    (bad : out.reg 10#5 ≠ 0) :
    reference size st (inputBlob c.cpu) z = (10,none) := by
  exact rejected fit valid (by rw [← parser_status count run]; exact bad)

#print axioms polynomial
#print axioms invalid_blob
end Crypto.Kzg.ComputeBlobKzgProof.RISCV64
