import Proofs.Secp256k1Sign.Pick
import Proofs.P256PointLoad.WordMemory

namespace Crypto.Secp256k1.Verify
open Crypto.P256.ModAdd (Words)

def difference (a b : Words) : BitVec 64 :=
  ((a.low ^^^ b.low) ||| (a.midLow ^^^ b.midLow)) |||
  ((a.midHigh ^^^ b.midHigh) ||| (a.high ^^^ b.high))

theorem difference_zero (a b : Words) : (difference a b == 0#64) = (a.value == b.value) := by
  have or_zero (x y : BitVec 64) : x ||| y = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by bv_kernel
  have xor_zero (x y : BitVec 64) : x ^^^ y = 0#64 ↔ x = y := by bv_kernel
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, difference,or_zero,xor_zero,Crypto.P256.PointLoad.words_value_injective.eq_iff]
  cases a
  cases b
  simp only [Words.mk.injEq,and_assoc]

end Crypto.Secp256k1.Verify
