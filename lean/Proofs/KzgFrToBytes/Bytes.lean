import Reference.KzgFrToBytes
import Proofs.ARM64.ImportedPaddingFinish
import Proofs.ModularAdd.LimbArithmetic
import Mathlib.Tactic.IntervalCases

namespace Crypto.Kzg.FrToBytes

open Arm64 (rev64)
open Crypto.P256.ModAdd (Words)
open EthLib.Base.ByteOrder (toLE)

def reverseWords (w : Words) : Words := ⟨rev64 w.high, rev64 w.midHigh, rev64 w.midLow, rev64 w.low⟩

private def packed (w : Words) : BitVec 256 := w.high ++ w.midHigh ++ w.midLow ++ w.low

private theorem packed_value (w : Words) : (packed w).toNat = w.value := by
  simp only [packed, BitVec.toNat_append]
  rw [← Nat.shiftLeft_add_eq_or_of_lt w.low.isLt, ← Nat.shiftLeft_add_eq_or_of_lt w.midLow.isLt,
    ← Nat.shiftLeft_add_eq_or_of_lt w.midHigh.isLt]
  simp only [Words.value, Nat.shiftLeft_eq, Crypto.P256.ModAdd.B, Nat.reducePow]
  omega

private theorem byte_at (w : Words) (i : Nat) (fit : i < 32) :
    (toLE 32 w.value)[i] = UInt8.ofBitVec ((packed w).extractLsb' (8 * i) 8) := by
  apply UInt8.toNat_inj.mp
  simp only [toLE, Vector.getElem_ofFn, UInt8.toNat_ofBitVec, ← packed_value]
  rfl

set_option maxHeartbeats 12000000 in
private theorem reverse_packed_byte (w : Words) (i : Nat) (fit : i < 32) :
    (packed (reverseWords w)).extractLsb' (8 * i) 8 = (packed w).extractLsb' (8 * (31 - i)) 8 := by
  interval_cases i <;> apply BitVec.eq_of_getLsbD_eq <;> intro k bit
  all_goals interval_cases k
  all_goals
    simp only [packed, reverseWords, Arm64.rev64]
    repeat' first | rw [BitVec.getLsbD_extractLsb'] | rw [BitVec.getLsbD_append]
    rfl

theorem encode_reversed (w : Words) : toLE 32 (reverseWords w).value = (toLE 32 w.value).reverse := by
  apply Vector.ext
  intro i fit
  rw [Vector.getElem_reverse, byte_at, byte_at, reverse_packed_byte w i fit]

#print axioms encode_reversed

end Crypto.Kzg.FrToBytes
