import Proofs.KzgRecoverCellsAndKzgProofs.Pointwise
import Proofs.KzgBatchInverse.Request

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Reciprocal
open Crypto.Baseline (Address)
open Arena (area VectorAt)
open BatchInverse (Request reference)
open Fft (encoded decoded read_encoded)
open EthLib.Cryptography.Kzg (CosetEvals)

def spec (l : Layout) (v : Input) (order : Address) : Request :=
  ⟨⟨(area l v .values).base,order,(area l v .reciprocals).base⟩,8192⟩

variable {l : Layout} {v : Input} {ys : Array CosetEvals} {m n : Arm64.Memory} {order : Address}

theorem inputs (h : VectorAt l v .values m (Transforms.output v ys .denominator)) :
    (spec l v order).inputs m = encoded (Transforms.output v ys .denominator) :=
  read_encoded h

attribute [local irreducible] EthLib.Cryptography.Bls.Fr.batchInverse Pipeline.denominator

theorem encoded_inverse (h : VectorAt l v .values m (Transforms.output v ys .denominator)) :
    BatchInverse.reference ((spec l v order).inputs m) = encoded (Pointwise.auxiliary v ys .quotient) := by
  rw [inputs h,BatchInverse.reference,decoded]
  simp only [encoded,Pointwise.auxiliary,Transforms.output,Pipeline.inverse]

theorem answer (h : VectorAt l v .values m (Transforms.output v ys .denominator))
    (out : (spec l v order).outputs n = BatchInverse.reference ((spec l v order).inputs m)) :
    VectorAt l v .reciprocals n (Pointwise.auxiliary v ys .quotient) := by
  rw [encoded_inverse h] at out
  apply ExtendedCells.encoded_rep (r := area l v .reciprocals) (m := n) (Pointwise.auxiliary v ys .quotient)
  exact out

#print axioms inputs
#print axioms encoded_inverse
#print axioms answer
end Crypto.Kzg.RecoverCellsAndKzgProofs.Reciprocal
