import Reference.X25519MulA24

namespace Crypto.X25519.Mul

open Crypto.X25519.Add (FieldElement modulus wordBound foldCarry foldCarry_residue)
open EthLib.Base.ByteOrder (ofLE)

def productReference (a b : FieldElement) : Nat := (ofLE a * ofLE b) % modulus

def RepresentsProduct (a b out : FieldElement) : Prop := ofLE out % modulus = productReference a b

def reduceProduct (n : Nat) : Nat := foldCarry (foldCarry (foldCarry n))

theorem reduction_bound {n : Nat} (hn : n < wordBound * wordBound) :
    reduceProduct n < wordBound := by
  have remainder := Nat.mod_lt n (by decide : 0 < wordBound)
  have quotient : n / wordBound < wordBound :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < wordBound)).mpr hn
  have first : foldCarry n < 39 * wordBound := by
    unfold foldCarry
    omega
  have generous : 39 * wordBound < Crypto.X25519.MulA24.factor * wordBound := by decide +kernel
  exact Crypto.X25519.MulA24.second_fold_bound (Nat.lt_trans first generous)

theorem reduction_residue (n : Nat) : reduceProduct n % modulus = n % modulus := by
  simp only [reduceProduct, foldCarry_residue]

theorem reduced_product_reference (a b : FieldElement) :
    reduceProduct (ofLE a * ofLE b) < wordBound ∧
      reduceProduct (ofLE a * ofLE b) % modulus = productReference a b := by
  have aFit : ofLE a < wordBound := EthLib.Base.ByteOrder.ofLE_lt a
  have bFit : ofLE b < wordBound := EthLib.Base.ByteOrder.ofLE_lt b
  exact ⟨reduction_bound (Nat.mul_lt_mul_of_lt_of_lt aFit bFit), reduction_residue _⟩

end Crypto.X25519.Mul
