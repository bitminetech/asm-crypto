import Reference.BlsFpToBytes
import Proofs.BlsFpNeg.Limbs
import Proofs.ARM64.ImportedPaddingFinish
import Mathlib.Tactic.IntervalCases

namespace Crypto.BlsFpToBytes

open Arm64 (rev64)
open Crypto.BlsFpNeg (Words)
open Crypto.X25519.Add (Word wordBytes)

def reverseWords (w : Words) : Words :=
  ⟨rev64 w.w5, rev64 w.w4, rev64 w.w3, rev64 w.w2, rev64 w.w1, rev64 w.w0⟩

private theorem word_byte (w : Word) (i : Nat) (fits : i < 8) :
    (wordBytes w)[i] = UInt8.ofBitVec (w.extractLsb' (8 * i) 8) := by
  apply UInt8.toNat_inj.mp
  simp only [wordBytes, EthLib.Base.ByteOrder.toLE, Vector.getElem_ofFn, UInt8.toNat_ofBitVec]
  rfl

private theorem reverse_word (w : Word) : wordBytes (rev64 w) = (wordBytes w).reverse := by
  apply Vector.ext
  intro i fits
  rw [Vector.getElem_reverse, word_byte, word_byte]
  apply congrArg UInt8.ofBitVec
  interval_cases i <;>
    apply BitVec.eq_of_getLsbD_eq <;> intro k kFits
  all_goals interval_cases k
  all_goals
    simp only [rev64]
    repeat' first | rw [BitVec.getLsbD_extractLsb'] | rw [BitVec.getLsbD_append]
    rfl

theorem bytes_reversed (w : Words) : (reverseWords w).bytes = w.bytes.reverse := by
  apply Vector.toList_inj.mp
  simp only [reverseWords, Words.bytes, Vector.toList_append, Vector.toList_reverse,
    reverse_word, List.reverse_append, List.append_assoc]

end Crypto.BlsFpToBytes
