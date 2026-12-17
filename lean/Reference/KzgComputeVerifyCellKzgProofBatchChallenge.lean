import EthLib.Cryptography.Kzg.Cells
import EthLib.Cryptography.Kzg.Core

set_option autoImplicit false

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

open EthLib.Cryptography.Kzg (Bytes48 Cell KZGCommitment KZGProof validateKzgG1
  cellToCosetEvals blsFieldToBytes computeVerifyCellKzgProofBatchChallenge)
open EthLib.Cryptography.Kzg.Constants (CELLS_PER_EXT_BLOB)

/-- Fixed-width elements in the five independently sized lists. Indices are
decoded little-endian words. Cell and point bytes remain untrusted. -/
structure Request where
  commitments : Array Bytes48
  commitmentIndices : Array UInt64
  cellIndices : Array UInt64
  cells : Array Cell
  proofs : Array Bytes48

abbrev Request.m (q : Request) := q.commitments.size
abbrev Request.n (q : Request) := q.commitmentIndices.size

def required (q : Request) := 2097152 + 8192 * (q.m + q.n)

def Lengths (q : Request) : Prop :=
  q.cellIndices.size = q.n ∧ q.cells.size = q.n ∧ q.proofs.size = q.n

instance (q : Request) : Decidable (Lengths q) := by unfold Lengths; infer_instance

/-- Follow the validation order of EthLib's challenge export on lists of
the declared widths. The core checks workspace before inspecting payloads. -/
def reference (capacity : Nat) (q : Request) : BitVec 64 × Option (Vector UInt8 32) :=
  if capacity < required q then (1, none)
  else if ¬ Lengths q then (15, none)
  else if ¬ q.commitments.all validateKzgG1 then (13, none)
  else if q.commitmentIndices.any (fun i => decide (q.m ≤ i.toNat)) then (17, none)
  else if q.cellIndices.any (fun i => decide (CELLS_PER_EXT_BLOB ≤ i.toNat)) then (16, none)
  else if ¬ q.proofs.all validateKzgG1 then (14, none)
  else match q.cells.mapM cellToCosetEvals with
    | .error _ => (10, none)
    | .ok values =>
      (0, some (blsFieldToBytes (computeVerifyCellKzgProofBatchChallenge
        (q.commitments.map KZGCommitment.mk) (q.commitmentIndices.map UInt64.toNat)
        (q.cellIndices.map UInt64.toNat) values (q.proofs.map KZGProof.mk))))

end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
