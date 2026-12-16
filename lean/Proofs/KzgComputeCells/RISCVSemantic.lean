import Proofs.KzgComputeCells.Reference
import Proofs.KzgBlobToPoly.RISCVEqual
import Proofs.KzgEvalToCoeff.RISCVEqual
import Proofs.KzgExtendedCells.RISCVEqual

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeCells.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.Fft (cells Canonical)
open Crypto.Kzg.FrInverse (decodeValue)
open EthLib.Cryptography.Kzg (Blob blobToPolynomial)
open EthLib.Base.ByteOrder (toLE)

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

theorem read_polynomial (count : c.n = 4096) (run : Crypto.Kzg.BlobToPoly.RISCV64.Result c out)
    (success : out.reg 10#5 = 0) :
    let r := BlobToPoly.valuesArea (c.cpu.reg 12#5) 4096
    Canonical r out.mem 4096 ∧
      blobToPolynomial (inputBlob c.cpu) = .ok ((words r out.mem 0 4096).map decodeValue).toArray := by
  intro r
  apply accepted ((parser_status count run).symm.trans success)
  · intro i hi
    have eq : Crypto.Kzg.BlobToPoly.RISCV64.outputs c = BlobToPoly.writtenPrefix (fields (inputBlob c.cpu)) :=
      congrArg BlobToPoly.writtenPrefix (input_eq count)
    rw [← eq] at hi ⊢
    have h := run.written i hi
    exact h
  · intro i
    exact (Crypto.P256.ModAdd.ARM64.readLimbs out.mem (BatchInverse.slot r i).base).value_lt

theorem extend_input {b : Address} {u v : CPU}
    (run : Crypto.Kzg.EvalToCoeff.RISCV64.Result b u v) :
    Canonical (Crypto.Kzg.EvalToCoeff.RISCV64.poly u) v.mem 4096 :=
  coefficients run.value.coefficients

theorem compose {b d : Address} {u v w z : CPU}
    {n : Nat} (fit : required ≤ n)
    (count : c.n = 4096) (parse : Crypto.Kzg.BlobToPoly.RISCV64.Result c out)
    (ok : out.reg 10#5 = 0)
    (transform : Crypto.Kzg.EvalToCoeff.RISCV64.Result b u v)
    (encode : Crypto.Kzg.ExtendedCells.RISCV64.Result d w z)
    (input : words (Crypto.Kzg.EvalToCoeff.RISCV64.poly u) u.mem 0 4096 =
      words (BlobToPoly.valuesArea (c.cpu.reg 12#5) 4096) out.mem 0 4096)
    (middle : words (Crypto.Kzg.ExtendedCells.RISCV64.coeff w) w.mem 0 4096 =
      words (Crypto.Kzg.EvalToCoeff.RISCV64.poly u) v.mem 0 4096) :
    reference n (inputBlob c.cpu) =
      (z.reg 10#5, some (ExtendedCells.readCells (Crypto.Kzg.ExtendedCells.RISCV64.output w) z.mem)) := by
  rw [encode.status]
  exact finished fit (read_polynomial count parse ok).2
    (middle.trans (transform.value.coefficients.trans (congrArg EvalToCoeff.reference input))) encode.value.bytes

#print axioms compose
end Crypto.Kzg.ComputeCells.RISCV64
