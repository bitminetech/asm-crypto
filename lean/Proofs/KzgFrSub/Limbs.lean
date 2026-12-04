import Reference.KzgFrSub
import Proofs.ModularSub.LimbArithmetic

namespace Crypto.Kzg.FrSub

open Crypto.P256.ModAdd
open EthLib.Base.ByteOrder (ofLE toLE)

def modulusWords : Words :=
  ⟨0xffffffff00000001, 0x53bda402fffe5bfe, 0x3339d80809a1d805, 0x73eda753299d7d48⟩

theorem modulus_words_value : modulusWords.value = modulus := by decide +kernel

theorem residues_reference (left right : Words) (leftBound : left.value < modulus)
    (rightBound : right.value < modulus) :
    toLE 32 (subtractResidues left right modulusWords).value =
      referenceBytes (toLE 32 left.value) (toLE 32 right.value) := by
  have read (w : Words) : ofLE (toLE 32 w.value) = w.value := by
    rw [EthLib.Base.ByteOrder.ofLE_toLE]
    exact Nat.mod_eq_of_lt w.value_lt
  rw [referenceBytes, read, read, subtractResidues_value, modulus_words_value]
  · rw [modulus_words_value]
    exact leftBound
  · rw [modulus_words_value]
    exact rightBound

end Crypto.Kzg.FrSub
