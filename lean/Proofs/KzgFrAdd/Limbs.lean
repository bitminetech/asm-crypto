import Reference.KzgFrAdd
import Proofs.KzgFrSub.Limbs

namespace Crypto.Kzg.FrAdd

open Crypto.Kzg.FrSub (modulus modulusWords modulus_words_value)
open Crypto.P256.ModAdd (B Words addLimbs addLimbs_value subLimbs selectLimbs selectLimbs_value)
open EthLib.Base.ByteOrder (ofLE toLE)

theorem sum_no_carry (left right : Words) (leftBound : left.value < modulus)
    (rightBound : right.value < modulus) : (addLimbs left right).2 = false := by
  have room : 2 * modulus < B ^ 4 := by decide +kernel
  have sum := addLimbs_value left right
  cases carry : (addLimbs left right).2
  · rfl
  · rw [carry] at sum
    simp only [Bool.toNat_true, Nat.mul_one] at sum
    omega

/-- The x86-64 core examines only the subtraction borrow because canonical inputs never carry. -/
theorem borrow_select (left right : Words) (leftBound : left.value < modulus)
    (rightBound : right.value < modulus) :
    let sum := (addLimbs left right).1
    let reduced := subLimbs sum modulusWords
    (if reduced.2 then sum else reduced.1) = selectLimbs left right modulusWords := by
  have carry := sum_no_carry left right leftBound rightBound
  dsimp only [selectLimbs]
  rw [carry]
  cases (subLimbs (addLimbs left right).1 modulusWords).2 <;> rfl

theorem residues_reference (left right : Words) (leftBound : left.value < modulus)
    (rightBound : right.value < modulus) :
    toLE 32 (selectLimbs left right modulusWords).value =
      referenceBytes (toLE 32 left.value) (toLE 32 right.value) := by
  have read (w : Words) : ofLE (toLE 32 w.value) = w.value := by
    rw [EthLib.Base.ByteOrder.ofLE_toLE]
    exact Nat.mod_eq_of_lt w.value_lt
  rw [referenceBytes, reference_modular, read, read, selectLimbs_value, modulus_words_value]
  · simpa [modulus_words_value] using leftBound
  · simpa [modulus_words_value] using rightBound
  · simpa only [read] using leftBound
  · simpa only [read] using rightBound

end Crypto.Kzg.FrAdd
