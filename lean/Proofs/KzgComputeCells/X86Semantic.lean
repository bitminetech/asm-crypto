import Proofs.KzgComputeCells.Reference
import Proofs.KzgBlobToPoly.X86Equal
import Proofs.KzgEvalToCoeff.X86Equal
import Proofs.KzgExtendedCells.X86Equal

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 22000
namespace Crypto.Kzg.ComputeCells.X86_64

open X86 (Cpu)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (words)
open Crypto.Kzg.Fft (cells Canonical)
open Crypto.Kzg.FrInverse (decodeValue)
open EthLib.Cryptography.Kzg (Blob blobToPolynomial)
open EthLib.Base.ByteOrder (toLE)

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

theorem read_polynomial (count : c.n = 4096) (run : Crypto.Kzg.BlobToPoly.X86_64.Result c out)
    (success : out.regs.get .rax = 0) :
    let r := BlobToPoly.valuesArea (c.cpu.regs.get .rdx) 4096
    Canonical r (Crypto.X86_64.byteView out.mem) 4096 ∧
      blobToPolynomial (inputBlob c.cpu) = .ok ((words r (Crypto.X86_64.byteView out.mem) 0 4096).map decodeValue).toArray := by
  intro r
  apply accepted ((parser_status count run).symm.trans success)
  · intro i hi
    have eq : Crypto.Kzg.BlobToPoly.X86_64.outputs c = BlobToPoly.writtenPrefix (fields (inputBlob c.cpu)) :=
      congrArg BlobToPoly.writtenPrefix (input_eq count)
    rw [← eq] at hi ⊢
    have h := run.written i hi
    have view (m : X86.Mem) (p : Address) :
        Crypto.P256.ModAdd.X86_64.readLimbs m p =
        Crypto.P256.ModAdd.ARM64.readLimbs (Crypto.X86_64.byteView m) p := by
      simp only [Crypto.P256.ModAdd.X86_64.readLimbs,Crypto.P256.ModAdd.ARM64.readLimbs]
    rw [view] at h
    exact h
  · intro i
    exact (Crypto.P256.ModAdd.ARM64.readLimbs (Crypto.X86_64.byteView out.mem) (BatchInverse.slot r i).base).value_lt

theorem extend_input {b : Address} {u v : Cpu} {p : Crypto.Kzg.EvalToCoeff.X86_64.Profile}
    (run : Crypto.Kzg.EvalToCoeff.X86_64.Result p b u v) :
    Canonical (Crypto.Kzg.EvalToCoeff.X86_64.poly u) (Crypto.X86_64.byteView v.mem) 4096 :=
  coefficients run.value.coefficients

theorem compose {b d : Address} {u v w z : Cpu} {p : Crypto.Kzg.EvalToCoeff.X86_64.Profile} {q : Crypto.Kzg.ExtendedCells.X86_64.Profile}
    {n : Nat} (fit : required ≤ n)
    (count : c.n = 4096) (parse : Crypto.Kzg.BlobToPoly.X86_64.Result c out)
    (ok : out.regs.get .rax = 0)
    (transform : Crypto.Kzg.EvalToCoeff.X86_64.Result p b u v)
    (encode : Crypto.Kzg.ExtendedCells.X86_64.Result q d w z)
    (input : words (Crypto.Kzg.EvalToCoeff.X86_64.poly u) (Crypto.X86_64.byteView u.mem) 0 4096 =
      words (BlobToPoly.valuesArea (c.cpu.regs.get .rdx) 4096) (Crypto.X86_64.byteView out.mem) 0 4096)
    (middle : words (Crypto.Kzg.ExtendedCells.X86_64.coeff w) (Crypto.X86_64.byteView w.mem) 0 4096 =
      words (Crypto.Kzg.EvalToCoeff.X86_64.poly u) (Crypto.X86_64.byteView v.mem) 0 4096) :
    reference n (inputBlob c.cpu) =
      (z.regs.get .rax, some (ExtendedCells.readCells (Crypto.Kzg.ExtendedCells.X86_64.output w) (Crypto.X86_64.byteView z.mem))) := by
  rw [encode.status]
  exact finished fit (read_polynomial count parse ok).2
    (middle.trans (transform.value.coefficients.trans (congrArg EvalToCoeff.reference input))) encode.value.bytes

#print axioms compose
end Crypto.Kzg.ComputeCells.X86_64
