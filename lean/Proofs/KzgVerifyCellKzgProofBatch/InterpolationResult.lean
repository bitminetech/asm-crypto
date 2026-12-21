import Proofs.KzgVerifyCellKzgProofBatch.InterpolationRows
import Proofs.KzgVerifyCellKzgProofBatch.ShiftProgress
import Proofs.KzgVerifyCellKzgProofBatch.CellValues
import Proofs.KzgInterpolate.Semantics

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open EthLib.Cryptography.Kzg (CosetEvals interpolateCosetEvals)
open EthLib.Cryptography.Bls (Fr)
open BatchInverse (residue words words_length slot)
open FrInverse (encodeValue)
open CellRow (make Holds)
open Table (Room)

variable {l : Layout} {v : Input} {k : Stack} {i j : Nat} {m t : Arm64.Memory}
  {y : CosetEvals} {coeff : Array Fr} {h : Fr} {r table inverse : Region}

attribute [local irreducible] words Interpolate.reference interpolateCosetEvals

theorem output {b : Region} (data : words r m 0 64 = y.toList.map encodeValue)
    (shift : residue m b.base = encodeValue h)
    (call : Interpolate.Complete r table b inverse m t)
    (ok : interpolateCosetEvals h y = .ok coeff) :
    words r t 0 64 = coeff.toList.map encodeValue := by
  have eq := congrArg₂ Interpolate.reference data shift
  exact (Except.ok.inj (call.matchSpec.symm.trans (eq.trans (call_interpolate _ _ _ ok))))

#print axioms output
end Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
