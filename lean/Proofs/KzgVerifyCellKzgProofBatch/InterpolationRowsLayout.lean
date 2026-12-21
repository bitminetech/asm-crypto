import Proofs.KzgVerifyCellKzgProofBatch.InterpolationInner
import Proofs.KzgVerifyCellKzgProofBatch.ShiftProgress
import Proofs.KzgVerifyCellKzgProofBatch.CellValues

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

theorem row_eq (l : Layout) (v : Input) (i : Nat) :
    (make l v i).poly = regionSlice (Columns.area l v 4) (2048 * i) 2048 := by
  rw [← CellRow.make_array l v i]
  simp only [CellRow.poly,CellRow.array,CellRow.make,BatchImages.Workspace.slot,regionSlice,
    BitVec.ofNat_add,BitVec.add_assoc]

theorem row_inside (b : Room l v k) (lt : i < v.commitments.size) :
    Within (make l v i).poly (Columns.area l v 4) := by
  rw [row_eq]
  exact regionSlice_inside _ _ _ (Columns.usable b.space.valid b.ready 4 (by decide)).valid
    (by change 2048 * i + 2048 ≤ 2048 * v.commitments.size; omega)

theorem rows_apart (b : Room l v k) (lt : i < j) (endAt : j < v.commitments.size) :
    (make l v i).poly.Disjoint (make l v j).poly := by
  rw [row_eq,row_eq]
  exact regionSlices_disjoint _ _ _ _ _ (Columns.usable b.space.valid b.ready 4 (by decide)).valid
    (by omega) (by change 2048 * j + 2048 ≤ 2048 * v.commitments.size; omega)

#print axioms row_eq
#print axioms row_inside
#print axioms rows_apart
end Crypto.Kzg.VerifyCellKzgProofBatch.Accumulator
