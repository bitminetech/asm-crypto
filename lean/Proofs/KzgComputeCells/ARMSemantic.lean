import Proofs.KzgComputeCells.Reference
import Proofs.KzgBlobToPoly.ARMEqual
import Proofs.KzgEvalToCoeff.ARMEqual
import Proofs.KzgExtendedCells.ARMEqual

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeCells.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.Fft (cells Canonical)
open Crypto.Kzg.FrInverse (decodeValue)
open EthLib.Cryptography.Kzg (Blob blobToPolynomial)
open EthLib.Base.ByteOrder (toLE)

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

theorem read_polynomial (count : c.n = 4096) (run : Crypto.Kzg.BlobToPoly.ARM64.Result c out)
    (success : out.readReg64 .x0 = 0) :
    let r := BlobToPoly.valuesArea (c.cpu.readReg64 .x2) 4096
    Canonical r out.mem 4096 ∧
      blobToPolynomial (inputBlob c.cpu) = .ok ((words r out.mem 0 4096).map decodeValue).toArray := by
  intro r
  apply accepted ((parser_status count run).symm.trans success)
  · intro i hi
    have eq : Crypto.Kzg.BlobToPoly.ARM64.outputs c = BlobToPoly.writtenPrefix (fields (inputBlob c.cpu)) :=
      congrArg BlobToPoly.writtenPrefix (input_eq count)
    rw [← eq] at hi ⊢
    have h := run.written i hi
    exact h
  · intro i
    exact (Crypto.P256.ModAdd.ARM64.readLimbs out.mem (BatchInverse.slot r i).base).value_lt

theorem extend_input {b : Address} {u v : State}
    (run : Crypto.Kzg.EvalToCoeff.ARM64.Result b u v) :
    Canonical (Crypto.Kzg.EvalToCoeff.ARM64.poly u) v.mem 4096 :=
  coefficients run.value.coefficients

theorem compose {b d : Address} {u v w z : State}
    {n : Nat} (fit : required ≤ n)
    (count : c.n = 4096) (parse : Crypto.Kzg.BlobToPoly.ARM64.Result c out)
    (ok : out.readReg64 .x0 = 0)
    (transform : Crypto.Kzg.EvalToCoeff.ARM64.Result b u v)
    (encode : Crypto.Kzg.ExtendedCells.ARM64.Result d w z)
    (input : words (Crypto.Kzg.EvalToCoeff.ARM64.poly u) u.mem 0 4096 =
      words (BlobToPoly.valuesArea (c.cpu.readReg64 .x2) 4096) out.mem 0 4096)
    (middle : words (Crypto.Kzg.ExtendedCells.ARM64.coeff w) w.mem 0 4096 =
      words (Crypto.Kzg.EvalToCoeff.ARM64.poly u) v.mem 0 4096) :
    reference n (inputBlob c.cpu) =
      (z.readReg64 .x0, some (ExtendedCells.readCells (Crypto.Kzg.ExtendedCells.ARM64.output w) z.mem)) := by
  rw [encode.status]
  exact finished fit (read_polynomial count parse ok).2
    (middle.trans (transform.value.coefficients.trans (congrArg EvalToCoeff.reference input))) encode.value.bytes

#print axioms compose
end Crypto.Kzg.ComputeCells.ARM64
