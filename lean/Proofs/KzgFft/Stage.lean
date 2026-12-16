import Proofs.KzgFft.Order

namespace Crypto.Kzg.Fft
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (fftStage)
open Crypto.Kzg.FrInverse (encodeValue)

abbrev Cells := Nat → Nat

def Represents {n : Nat} (a : Cells) (x : Vector Fr n) :=
  ∀ (i : Nat) (hi : i < n), a i = encodeValue x[i]

/-- At pair j, earlier pairs contain the EthLib stage result. Later pairs
    and pair j itself still contain their original values. -/
def PartialStage {n m h : Nat} (roots x : Vector Fr n) (size : n = m * (2*h))
    (j : Nat) (a : Cells) :=
  ∀ (i : Nat) (hi : i < n), a i = encodeValue
    (if ordinal h i < j then (fftStage roots x m h size)[i] else x[i])

structure Updated (n h j : Nat) (a b : Cells) (left right : Fr) : Prop where
  sum : b (low h j) = encodeValue (left + right)
  difference : b (high h j) = encodeValue (left - right)
  other : ∀ i, i < n → i ≠ low h j → i ≠ high h j → b i = a i

variable {n m h j : Nat} {roots x : Vector Fr n} {size : n = m * (2*h)} {a b : Cells}

theorem Represents.start (r : Represents a x) (roots : Vector Fr n) (size : n = m * (2*h)) :
    PartialStage roots x size 0 a := by
  intro i hi
  rw [if_neg (Nat.not_lt_zero _)]
  exact r i hi

theorem PartialStage.inputs (p : PartialStage roots x size j a) (hj : j < m*h) :
    a (low h j) = encodeValue (x[low h j]'(low_lt size hj)) ∧
    a (high h j) = encodeValue (x[high h j]'(high_lt size hj)) := by
  have hh := width_pos hj
  rw [p _ (low_lt size hj),p _ (high_lt size hj),ordinal_low hh,ordinal_high hh,
    if_neg (Nat.lt_irrefl j),if_neg (Nat.lt_irrefl j)]
  exact ⟨rfl,rfl⟩

theorem PartialStage.advance (p : PartialStage roots x size j a) (hj : j < m*h)
    (w : Updated n h j a b (x[low h j]'(low_lt size hj)) (product roots x size hj)) :
    PartialStage roots x size (j+1) b := by
  intro i hi
  have hh := width_pos hj
  by_cases l : i = low h j
  · subst i
    rw [ordinal_low hh,if_pos (Nat.lt_succ_self j),fst_eq roots x size hj]
    exact w.sum
  by_cases r : i = high h j
  · subst i
    rw [ordinal_high hh,if_pos (Nat.lt_succ_self j),snd_eq roots x size hj]
    exact w.difference
  have neq := other hh l r
  have same : ordinal h i < j+1 ↔ ordinal h i < j := by omega
  rw [w.other i hi l r,p i hi,if_congr same rfl rfl]

theorem PartialStage.finish (p : PartialStage roots x size (m*h) a) :
    Represents a (fftStage roots x m h size) := by
  intro i hi
  rw [p i hi,if_pos (ordinal_lt size hi)]

#print axioms PartialStage.advance
end Crypto.Kzg.Fft
