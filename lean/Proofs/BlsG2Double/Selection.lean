import Proofs.BlsG1Double.SelectMemory
import Proofs.BlsFp12Conjugate.CopyMemory
import Proofs.BlsFpNeg.ARM64Serial

set_option autoImplicit false

namespace Crypto.BlsG2Double

open Crypto.BlsFp12Conjugate (Word)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double (selectMemory)

theorem selected_component (m : Arm64.Memory) (dst original computed : Word) (zero : Bool)
    (i : Fin 6) :
    readWords (selectMemory m dst original computed zero 36) (dst + BitVec.ofNat 64 (48*i.val)) =
      readWords m ((if zero then original else computed) + BitVec.ofNat 64 (48*i.val)) := by
  generalize h : selectMemory m dst original computed zero 36 = out
  have word (j : Fin 6) :
      out.read64
        (dst + BitVec.ofNat 64 (48*i.val) + BitVec.ofNat 64 (8*j.val)) =
      m.read64 ((if zero then original else computed) + BitVec.ofNat 64 (48*i.val) + BitVec.ofNat 64 (8*j.val)) := by
    have offset : 48*i.val+8*j.val = 8*(6*i.val+j.val) := by omega
    rw [← h]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, offset, selectMemory]
    have bound : 6*i.val+j.val < 36 := by have := i.isLt; have := j.isLt; omega
    exact writeWords_word _ _ _ _ _ bound (by decide)
  have zeroOffset := word 0
  simp only [Fin.val_zero, Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at zeroOffset
  simp only [readWords, Crypto.BlsFpNeg.Words.mk.injEq]
  exact ⟨zeroOffset, word 1, word 2, word 3, word 4, word 5⟩

end Crypto.BlsG2Double
