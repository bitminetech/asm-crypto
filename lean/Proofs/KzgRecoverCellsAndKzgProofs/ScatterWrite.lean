import Proofs.KzgRecoverCellsAndKzgProofs.ScatterSlot

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 3500000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter
open Arena (area usable Impact VectorAt)
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Reference.KzgCellIndices (check indexValue)
open Crypto.Kzg.BatchInverse (slot residue Outside)
open Crypto.Kzg.Fft (cells values)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Kzg (CosetEvals)
open CellRow (make Holds)
open Table (Room)
open Transfer (Fits Copied)

variable {l : Layout} {v : Input} {k : Stack} {i ci j : Nat}
  {m n : Arm64.Memory} {ys : List CosetEvals} {y : CosetEvals}

def Write (l : Layout) (v : Input) (i ci : Nat) :=
  Copied (make l v i).poly.base (target l v ci).base 2048

theorem Write.outside (h : Write l v i ci m n) (r : Room l v k)
    (lt : i < v.indices.length) (ok : ci < 128) : Outside (target l v ci) m n :=
  h.frame (fits r lt ok)

theorem Write.frame (h : Write l v i ci m n) (r : Room l v k)
    (lt : i < v.indices.length) (ok : ci < 128) : Impact l v k .extended m n :=
  ⟨fun q _ _ miss => h.outside r lt ok q (fun z => miss ((location r ok).2 q z))⟩

theorem Write.scalarAt (h : Write l v i ci m n)
    (hit : 64 * ci ≤ j ∧ j < 64 * ci + 64) :
    cells (area l v .extended) n j = cells (make l v i).poly m (j - 64 * ci) := by
  have eq : (slot (area l v .extended) j).base =
      (target l v ci).base + BitVec.ofNat 64 (32 * (j - 64 * ci)) := by
    simp only [slot,target,regionSlice,BitVec.add_assoc,← BitVec.ofNat_add]
    rw [show 2048 * ci + 32 * (j - 64 * ci) = 32 * j by omega]
  rw [cells,eq]
  exact Copied.scalar h _ (by omega)

theorem Write.scatter {acc : Pipeline.Block} (h : Write l v i ci m n) (r : Room l v k)
    (lt : i < v.indices.length) (ok : ci < 128) (row : Holds (make l v i) m y)
    (prev : VectorAt l v .extended m acc) :
    VectorAt l v .extended n (Pipeline.scatter acc (ci,y)) := by
  intro j hj
  rw [Pipeline.scatterValue ok]
  change j < 8192 at hj
  by_cases hit : 64 * ci ≤ j ∧ j < 64 * ci + 64
  · rw [if_pos hit,h.scalarAt hit]
    exact held row (by omega)
  · rw [if_neg hit,← prev j hj]
    have valid : (area l v .extended).Valid := (usable r.space.valid r.ready .extended).valid
    have fits : 32*j + 32 ≤ (area l v .extended).bytes := by change _ ≤ 262144; omega
    exact (h.outside r lt ok).other (regionSlice_valid _ _ _ valid fits) rfl (separate r ok hj hit)

theorem step (r : Room l v k) (lt : i < v.indices.length)
    (length : ys.length = v.cells.size) (data : CellRow.Checked l v ys m)
    (prev : VectorAt l v .extended m (Pipeline.rows v ys.toArray i))
    (write : Write l v i (indexValue v.indices[i]) m n) :
    VectorAt l v .extended n (Pipeline.rows v ys.toArray (i+1)) := by
  have size : ys.toArray.size = v.indices.length := by rw [List.size_toArray,length,r.ready.lengths]
  have hi : i < ys.length := by rw [length,r.ready.lengths]; exact lt
  rw [Pipeline.rowsStep size lt,List.getElem_toArray]
  exact write.scatter r lt (index r.ready lt) (data.stored i hi) prev

#print axioms Write.outside
#print axioms Write.frame
#print axioms Write.scalarAt
#print axioms Write.scatter
#print axioms step
end Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter
