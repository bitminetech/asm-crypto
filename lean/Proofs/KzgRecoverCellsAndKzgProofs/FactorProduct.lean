import Proofs.KzgRecoverCellsAndKzgProofs.FactorPrefix

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs
open EthLib.Cryptography.Kzg (addPolynomialcoeff multiplyPolynomialcoeff vanishingPolynomialcoeff
  PolynomialCoeff constructVanishingPolynomial)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Montgomery

namespace Factor

def product (p : Array Fr) (x : Fr) := partialProduct p x p.size

theorem multiply (p : Array Fr) (x : Fr) (bound : p.size ≤ 64) :
    multiplyPolynomialcoeff p #[-x, Fr.one] = .ok (product p x) := by
  rw [multiplyPolynomialcoeff,if_neg (by change ¬ p.size + 2 > 8192; omega)]
  have h : (Array.finRange p.size).extract 0 p.size = Array.finRange p.size := by simp
  rw [product,partialProduct,h]
  rfl

theorem productSize (p : Array Fr) (x : Fr) : (product p x).size = p.size + 1 :=
  size (Nat.le_refl _)

variable {p : Array Fr} (x : Fr)

theorem leading (positive : 0 < p.size) : coeff (product p x) p.size = coeff p (p.size-1) := by
  rw [product,atIndex (Nat.le_refl _) (Nat.le_refl _),if_pos rfl,prior,if_neg (by omega)]

theorem middle {k : Nat} (lo : 0 < k) (hi : k < p.size) :
    coeff (product p x) k = coeff p (k-1) - x * coeff p k := by
  rw [product,atIndex (Nat.le_refl _) (by omega),if_neg (by omega),update,prior,if_neg (by omega)]

theorem constant (positive : 0 < p.size) :
    coeff (product p x) 0 = -(x * coeff p 0) := by
  rw [product,atIndex (Nat.le_refl _) (by omega),if_neg (by omega),update,prior,if_pos rfl,
    ← subtract,Fr.add_zero]
  apply toZMod_injective
  rw [toZMod_mul,toZMod_neg,toZMod_neg,toZMod_mul,neg_mul]

#print axioms multiply
#print axioms productSize
#print axioms leading
#print axioms middle
#print axioms constant
end Factor
end Crypto.Kzg.RecoverCellsAndKzgProofs
