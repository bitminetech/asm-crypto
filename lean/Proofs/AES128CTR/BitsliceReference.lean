import Reference.AES128Bitslice
import Proofs.AES128CTR.Transpose

namespace Crypto.AES128CTR

theorem bitslice_reference (input : Words) (inverse : Bool) :
    (if inverse then unbitslice input else bitslice input) = Crypto.Reference.aes128Bitslice inverse input := by
  funext word
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  let byte : Fin 8 := ⟨bit / 8, by omega⟩
  let position : Fin 8 := ⟨bit % 8, Nat.mod_lt _ (by decide)⟩
  have index : 8 * byte.val + position.val = bit := by dsimp [byte, position]; omega
  have byteIndex : Fin.ofNat 8 (bit / 8) = byte := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt byte.isLt
  have positionIndex : Fin.ofNat 8 (bit % 8) = position := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt position.isLt
  have length : bit < (List.ofFn fun j : Fin 64 =>
      if inverse then
        (input (Fin.ofNat 8 (j.val % 8))).getLsbD (8 * word.val + j.val / 8)
      else
        (input (Fin.ofNat 8 (j.val / 8))).getLsbD (8 * (j.val % 8) + word.val)).length := by
    simpa only [List.length_ofFn] using inside
  simp only [Crypto.Reference.aes128Bitslice, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem length, List.getElem_ofFn,
    Option.getD_some, inside, decide_true, Bool.true_and]
  cases inverse
  · simp only [Bool.false_eq_true, if_false, byteIndex]
    conv_lhs => rw [← index]
    exact bitslice_at input word byte position
  · simp only [ite_true, positionIndex]
    conv_lhs => rw [← index]
    exact unbitslice_at input word byte position

theorem bitslice_mode_reference (input : Words) (mode : BitVec 64) :
    (if mode = 0#64 then bitslice input else unbitslice input) =
      Crypto.Reference.aes128Bitslice (mode != 0#64) input := by
  by_cases forward : mode = 0#64
  · simpa [forward] using bitslice_reference input false
  · have neq : (mode == 0#64) = false := beq_eq_false_iff_ne.mpr forward
    simpa [bne, forward, neq] using bitslice_reference input true

end Crypto.AES128CTR
