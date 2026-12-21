import Proofs.KzgRecoverCellsAndKzgProofs.Transfer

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

def target (l : Layout) (v : Input) (ci : Nat) :=
  regionSlice (area l v .extended) (2048 * ci) 2048

theorem index (r : Ready v) (lt : i < v.indices.length) : indexValue v.indices[i] < 128 := by
  have valid := r.valid
  unfold check at valid
  split at valid
  · next h =>
    exact of_decide_eq_true (List.all_eq_true.mp h _ (List.getElem_mem lt))
  · contradiction

theorem location (r : Room l v k) (ok : ci < 128) :
    (target l v ci).Valid ∧ Within (target l v ci) (area l v .extended) := by
  have valid : (area l v .extended).Valid := (usable r.space.valid r.ready .extended).valid
  have limit : 2048 * ci + 2048 ≤ (area l v .extended).bytes := by change _ ≤ 262144; omega
  exact ⟨regionSlice_valid _ _ _ valid limit, regionSlice_inside _ _ _ valid limit⟩

theorem fits (r : Room l v k) (lt : i < v.indices.length) (ok : ci < 128) :
    Fits (make l v i).poly.base (target l v ci).base 2048 := by
  have bound := lt_of_lt_of_eq lt r.ready.lengths.symm
  have src := CellRow.make_valid r.space.valid r.ready bound
  have dst := location r ok
  have sep := Arena.separate r.space.valid r.ready (by decide : Arena.Area.evaluations ≠ .extended)
  exact ⟨src.buffer.valid,dst.1,fun q hit =>
    sep q ⟨Arena.rowInside r bound q hit.1,dst.2 q hit.2⟩,by decide⟩

theorem targetBase (l : Layout) (v : Input) (ci : Nat) :
    (area l v .extended).base + (BitVec.ofNat 64 ci <<< 11) = (target l v ci).base := by
  change _ = (area l v .extended).base + BitVec.ofNat 64 (2048 * ci)
  rw [BitVec.ofNat_mul]
  bv_omega

theorem separate (r : Room l v k) (ok : ci < 128) (lt : j < 8192)
    (miss : ¬(64 * ci ≤ j ∧ j < 64 * ci + 64)) :
    (target l v ci).Disjoint (slot (area l v .extended) j) := by
  have valid : (area l v .extended).Valid := (usable r.space.valid r.ready .extended).valid
  have size : (area l v .extended).bytes = 262144 := rfl
  by_cases low : j < 64 * ci
  · have h := regionSlices_disjoint _ (32*j) 32 (2048*ci) 2048 valid (by omega) (by omega)
    exact fun q hit => h q hit.symm
  · exact regionSlices_disjoint _ _ _ _ _ valid (by omega) (by omega)

theorem held {row : CellRow} (h : Holds row m y) (lt : j < 64) :
    cells row.poly m j = encodeValue (Factor.coeff y j) := by
  rw [h.result,Factor.coeff,dif_pos (by simpa only [Vector.size_toArray] using lt)]
  exact h.canonical.rep j lt

#print axioms index
#print axioms location
#print axioms fits
#print axioms targetBase
#print axioms separate
#print axioms held
end Crypto.Kzg.RecoverCellsAndKzgProofs.Scatter
