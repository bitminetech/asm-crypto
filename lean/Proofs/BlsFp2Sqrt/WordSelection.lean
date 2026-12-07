import Proofs.BlsFpSqrt.Words

namespace Crypto.BlsFp2Sqrt

open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpSqrt (differences differences_zero)

def mask (selectRight : Bool) : BitVec 64 :=
  if selectRight then -1#64 else 0#64

theorem select_word (left right : BitVec 64) (selectRight : Bool) :
    left ^^^ ((left ^^^ right) &&& mask selectRight) =
      if selectRight then right else left := by
  cases selectRight with
  | false => simp [mask]
  | true =>
    change left ^^^ ((left ^^^ right) &&& mask true) = right
    rw [show mask true = BitVec.allOnes 64 by decide +kernel,
      BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem swap_words (left right : BitVec 64) (swap : Bool) :
    let a := (left ^^^ right) &&& mask swap
    (left ^^^ a, right ^^^ a) = if swap then (right, left) else (left, right) := by
  dsimp only
  rw [select_word left right swap, BitVec.xor_comm left right, select_word right left swap]
  cases swap <;> rfl

def loadDifference (a b : Words) (acc : BitVec 64) (slot : Fin 6) : BitVec 64 :=
  acc ||| (Crypto.BlsFpNeg.ARM64.nthWord a slot.val ^^^ Crypto.BlsFpNeg.ARM64.nthWord b slot.val)

theorem six_differences (a b : Words) :
    ([0, 1, 2, 3, 4, 5] : List (Fin 6)).foldl (loadDifference a b) 0#64 = differences a b := by
  simp only [List.foldl_cons, List.foldl_nil, loadDifference, Crypto.BlsFpNeg.ARM64.nthWord,
    BitVec.zero_or, differences]

theorem compare_zero (a b : Words) :
    ([0, 1, 2, 3, 4, 5] : List (Fin 6)).foldl (loadDifference a b) 0#64 = 0#64 ↔ a.value = b.value := by
  rw [six_differences, differences_zero]

end Crypto.BlsFp2Sqrt
