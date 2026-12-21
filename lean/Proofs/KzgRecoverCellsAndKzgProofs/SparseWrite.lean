import Proofs.KzgRecoverCellsAndKzgProofs.Sparse

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 32000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Short
open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.Kzg.BatchInverse (slot residue scalar_same load_same)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.Fft (cells)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (CosetEvals)
open Table (Room)
open Arena (area Area Impact usable)
open Pipeline (absent)
open Factor (coeff)

variable {l : Layout} {v : Input} {k : Stack} {a b : Area} {i j : Nat}
  {m n t : Arm64.Memory} {ys : List CosetEvals} {p : Array Fr} {x : Fr}

open Arena (VectorAt)
open Transfer (Fits Copied)

def target (l : Layout) (v : Input) (i : Nat) := slot (area l v .coefficients) (64 * i)

theorem indexBound (r : Room l v k) (hi : i < (full v).size) : i ≤ 64 := by
  rw [fullSize] at hi
  exact (Nat.le_of_lt_succ hi).trans (absent_size r.ready)

theorem destination (r : Room l v k) (hi : i < (full v).size) :
    (target l v i).Valid ∧ Within (target l v i) (area l v .coefficients) := by
  have ok : (area l v .coefficients).Valid := (usable r.space.valid r.ready .coefficients).valid
  have le := indexBound r hi
  have bound : 32 * (64 * i) + 32 ≤ (area l v .coefficients).bytes := by change _ ≤ 262144;omega
  exact ⟨regionSlice_valid _ _ _ ok bound,regionSlice_inside _ _ _ ok bound⟩

theorem strideFits (r : Room l v k) (hi : i < (full v).size) :
    Fits (digit l v i).base (target l v i).base 32 := by
  obtain ⟨src,left⟩ := valid r (indexBound r hi)
  obtain ⟨dst,right⟩ := destination r hi
  have diff := Arena.separate r.space.valid r.ready (by decide : Area.short ≠ .coefficients)
  exact ⟨src,dst,fun q h => diff q ⟨left q h.1,right q h.2⟩,by decide⟩

theorem away (r : Room l v k) (hi : i < (full v).size) (lt : j < 8192) (miss : j ≠ 64 * i) :
    (target l v i).Disjoint (slot (area l v .coefficients) j) := by
  have bound := indexBound r hi
  have ok : (area l v .coefficients).Valid := (usable r.space.valid r.ready .coefficients).valid
  have size : (area l v .coefficients).bytes = 262144 := rfl
  by_cases lo : j < 64 * i
  · have h := regionSlices_disjoint _ (32*j) 32 (32*(64 * i)) 32 ok (by omega) (by omega)
    exact fun q hit => h q hit.symm
  · exact regionSlices_disjoint _ _ _ _ _ ok (by omega) (by omega)

theorem stride (r : Room l v k) (hi : i < (full v).size) (p : Holds l v (full v) m)
    (prev : VectorAt l v .coefficients m (sparse v i))
    (copy : Copied (digit l v i).base (target l v i).base 32 m n) :
    Impact l v k .coefficients m n ∧ VectorAt l v .coefficients n (sparse v (i+1)) := by
  have out : Crypto.Kzg.BatchInverse.Outside (target l v i) m n := copy.frame (strideFits r hi)
  refine ⟨⟨fun q _ _ miss => out q (fun z => miss ((destination r hi).2 q z))⟩,?_⟩
  intro j hj
  change j < 8192 at hj
  rw [sparseStep v i j hj]
  by_cases eq : j = 64 * i
  · rw [if_pos eq,eq]
    exact (copiedScalar copy).trans (p i hi)
  · rw [if_neg eq,← prev j hj]
    have ok : (area l v .coefficients).Valid := (usable r.space.valid r.ready .coefficients).valid
    have bound : 32*j + 32 ≤ (area l v .coefficients).bytes := by change _ ≤ 262144; omega
    exact out.other (regionSlice_valid _ _ _ ok bound) rfl (away r hi hj eq)

#print axioms indexBound
#print axioms destination
#print axioms strideFits
#print axioms away
#print axioms stride
end Crypto.Kzg.RecoverCellsAndKzgProofs.Short
