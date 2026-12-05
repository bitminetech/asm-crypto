import Reference.BlsFpFromBytes
import Proofs.BlsFpToBytes.Reversal

namespace Crypto.BlsFpFromBytes

open Crypto.BlsFpNeg (FieldElement Words subLimbs modulusWords modulus modulusWords_value subLimbs_value ofLE_words)
open Crypto.BlsFpToBytes (reverseWords)
open Crypto.X25519.Add (B)
open EthLib.Base.ByteOrder (ofBE ofLE ofBE_toList_eq_ofLE_reverse)

theorem input_value_list (input : FieldElement) : inputValue input = ofBE input.toList := by
  unfold inputValue
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have fit : i < 48 := by simpa using hi₁
    rw [List.getElem_ofFn]
    simp [inputBytes, getElem!_pos, fit]

theorem input_words_value (storage : Words) : inputValue storage.bytes = (reverseWords storage).value := by
  rw [input_value_list, ofBE_toList_eq_ofLE_reverse, ← Crypto.BlsFpToBytes.bytes_reversed, ofLE_words]

theorem compared (value : Words) : (subLimbs value modulusWords).2 = true ↔ value.value < modulus := by
  have relation := subLimbs_value value modulusWords
  have fit := (subLimbs value modulusWords).1.value_lt
  rw [modulusWords_value] at relation
  cases borrow : (subLimbs value modulusWords).2 <;> simp [borrow] at relation ⊢ <;> omega

end Crypto.BlsFpFromBytes
