import Proofs.KzgRecoverCellsAndKzgProofs.Factor

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs
open EthLib.Cryptography.Kzg (addPolynomialcoeff multiplyPolynomialcoeff vanishingPolynomialcoeff
  PolynomialCoeff constructVanishingPolynomial)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Montgomery

namespace Factor

def coeff (p : Array Fr) (j : Nat) := if h : j < p.size then p[j] else Fr.zero
def prior (p : Array Fr) (j : Nat) := if j = 0 then Fr.zero else coeff p (j-1)
def update (p : Array Fr) (x : Fr) (j : Nat) := prior p j - x * coeff p j

def partialProduct (p : Array Fr) (x : Fr) (n : Nat) :=
  ((Array.finRange p.size).extract 0 n).foldl
    (fun r i => advance r x p[i] i.val) #[Fr.zero]

variable {p : Array Fr} {x : Fr} {n : Nat}

theorem next (lt : n < p.size) :
    partialProduct p x (n+1) = advance (partialProduct p x n) x p[n] n := by
  have len : n < (Array.finRange p.size).size := by simpa using lt
  rw [partialProduct,Array.extract_succ_right (by omega) len,Array.foldl_push,Array.getElem_finRange]
  rfl

theorem size (bound : n ≤ p.size) : (partialProduct p x n).size = n + 1 := by
  induction n with
  | zero => simp [partialProduct]
  | succ n ih => rw [next bound,advanceSize x _ (ih (by omega))]

theorem atIndex (bound : n ≤ p.size) {j : Nat} (small : j ≤ n) :
    coeff (partialProduct p x n) j = if j = n then prior p j else update p x j := by
  induction n with
  | zero =>
    have eq : j = 0 := by omega
    subst j
    simp [partialProduct,coeff,prior]
  | succ n ih =>
    have len := size (x := x) (show n ≤ p.size by omega)
    have prev := ih (by omega)
    rw [next bound]
    have inner := advanceSize x p[n] len
    rw [coeff,dif_pos (by omega),advanceAt _ _ len]
    by_cases top : j = n + 1
    · subst j
      simp only [dif_neg (by omega : ¬n + 1 < (partialProduct p x n).size)]
      simp [prior,coeff,show n < p.size from bound]
      rfl
    have inRange : j < (partialProduct p x n).size := by omega
    have eq := prev (by omega)
    rw [coeff,dif_pos inRange] at eq
    rw [dif_pos inRange,eq,if_neg top]
    by_cases last : j = n
    · subst j
      simp only [if_true,if_neg (Nat.lt_irrefl _),update,coeff,dif_pos (show n < p.size from bound)]
      rfl
    · rw [if_pos (show j < n by omega),if_neg last]

#print axioms next
#print axioms size
#print axioms atIndex
end Factor
end Crypto.Kzg.RecoverCellsAndKzgProofs
