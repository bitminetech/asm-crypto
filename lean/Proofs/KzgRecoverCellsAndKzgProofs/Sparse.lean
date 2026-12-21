import Proofs.KzgRecoverCellsAndKzgProofs.ShortDomain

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

open Pipeline (Block zeroCoeff)
def full (v : Input) := polynomial v (absent v).size

theorem fullSize (v : Input) : (full v).size = (absent v).size + 1 := size (Nat.le_refl _)

def sparse (v : Input) (i : Nat) : Block :=
  Vector.ofFn fun j => if j.val % 64 = 0 ∧ j.val / 64 < i then
    coeff (full v) (j.val / 64) else Fr.zero

theorem sparseZero (v : Input) : sparse v 0 = Pipeline.empty := by
  ext j h
  simp [sparse,Pipeline.empty]

private theorem element {n j : Nat} (f : Fin n → Fr) (h : j < n) :
    (Vector.ofFn f)[j] = f ⟨j,h⟩ := by simp

theorem sparseGet {j : Nat} (v : Input) (i : Nat) (hj : j < 8192) :
    (sparse v i)[j] = if j % 64 = 0 ∧ j / 64 < i then coeff (full v) (j / 64) else Fr.zero :=
  element _ hj

theorem sparseStep (v : Input) (i j : Nat) (hj : j < 8192) :
    (sparse v (i+1))[j] = if j = 64 * i then coeff (full v) i else (sparse v i)[j] := by
  rw [sparseGet v _ hj,sparseGet v _ hj]
  by_cases eq : j = 64 * i
  · subst j
    simp
  · rw [if_neg eq]
    have same : (j % 64 = 0 ∧ j / 64 < i+1) ↔ (j % 64 = 0 ∧ j / 64 < i) := by omega
    simp only [same]

private theorem expandEqual (n : Nat) (p : Array Fr) :
    (Vector.ofFn (n := n) fun j => if j.val % 64 = 0 ∧ j.val / 64 < p.size
      then coeff p (j.val / 64) else Fr.zero).toArray =
    Array.ofFn (n := n) fun j => if h : j.val % 64 = 0 ∧ j.val / 64 < p.size
      then p[j.val / 64] else Fr.zero := by
  apply Array.ext
  · simp
  intro j hj hk
  rw [Vector.getElem_toArray,Vector.getElem_ofFn,Array.getElem_ofFn]
  change (if j % 64 = 0 ∧ j / 64 < p.size then coeff p (j / 64) else Fr.zero) =
    if h : j % 64 = 0 ∧ j / 64 < p.size then p[j / 64] else Fr.zero
  split
  · next h => rw [coeff,dif_pos h.2]
  · rfl

theorem sparseDone (v : Input) : (sparse v (full v).size).toArray = zeroCoeff v :=
  expandEqual 8192 (full v)

#print axioms fullSize
#print axioms sparseZero
#print axioms sparseGet
#print axioms sparseStep
#print axioms sparseDone
end Crypto.Kzg.RecoverCellsAndKzgProofs.Short
