import Proofs.X25519Add.Limbs

namespace Crypto.X25519.Add

open EthLib.Base.ByteOrder (ofLE ofLE_eq_foldr ofLE_toLE toLE)

private def digits (bytes : List UInt8) : Nat :=
  bytes.foldr (fun byte acc => byte.toNat + 256 * acc) 0

private theorem digits_append (a b : List UInt8) :
    digits (a ++ b) = digits a + 256 ^ a.length * digits b := by
  induction a with
  | nil => simp [digits]
  | cons x xs ih =>
    change x.toNat + 256 * digits (xs ++ b) =
      x.toNat + 256 * digits xs + 256 ^ (xs.length + 1) * digits b
    rw [ih, Nat.mul_add, Nat.pow_succ]
    ac_rfl

theorem ofLE_append {m n : Nat} (a : Vector UInt8 m) (b : Vector UInt8 n) :
    ofLE (a ++ b) = ofLE a + 256 ^ m * ofLE b := by
  simp only [ofLE_eq_foldr, Vector.toList_append]
  change digits (a.toList ++ b.toList) = digits a.toList + 256 ^ m * digits b.toList
  rw [digits_append, Vector.length_toList]

def wordBytes (w : Word) : Vector UInt8 8 := toLE 8 w.toNat

theorem ofLE_wordBytes (w : Word) : ofLE (wordBytes w) = w.toNat := by
  rw [wordBytes, ofLE_toLE]
  exact Nat.mod_eq_of_lt w.isLt

def Words.bytes (w : Words) : FieldElement :=
  wordBytes w.low ++ (wordBytes w.midLow ++ (wordBytes w.midHigh ++ wordBytes w.high))

theorem ofLE_words (w : Words) : ofLE w.bytes = w.value := by
  simp only [Words.bytes, ofLE_append, ofLE_wordBytes, Words.value, B, Nat.reducePow]
  omega

theorem final_field_reference (a b : Words) :
    RepresentsSum a.bytes b.bytes (addLastCarry38 (addCarry38 (addLimbs a b))).bytes := by
  simpa only [RepresentsSum, sumReference, ofLE_words] using final_arithmetic a b

end Crypto.X25519.Add
