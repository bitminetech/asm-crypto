import Proofs.X25519Add.FieldLayout
import Reference.Ed25519FePow

namespace Crypto.Ed25519.FePow

open Crypto.X25519.Add (B Word Words ofLE_words)
open EthLib.Base.ByteOrder (ofLE)

def exponentLimb (w : Words) (i : Fin 4) : Word :=
  match i.val with
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

set_option maxHeartbeats 2000000 in
theorem exponent_word_eq (w : Words) (i : Fin 4) :
    exponentWord (ofLE w.bytes) i.val = exponentLimb w i := by
  obtain ⟨i, bound⟩ := i
  have a := w.low.isLt
  have b := w.midLow.isLt
  have c := w.midHigh.isLt
  have d := w.high.isLt
  apply BitVec.eq_of_toNat_eq
  rw [exponentWord, ofLE_words, BitVec.toNat_ofNat]
  interval_cases i <;> simp only [exponentLimb, Words.value, B, Nat.reduceMul, Nat.reducePow] at * <;> omega

end Crypto.Ed25519.FePow
