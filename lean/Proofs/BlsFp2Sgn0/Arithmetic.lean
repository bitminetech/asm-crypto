import Reference.BlsFp2Sgn0
import Proofs.BlsFp2SignBit.Arithmetic

namespace Crypto.BlsFp2Sgn0

open Crypto.BlsFpNeg (Words ofLE_words)
open EthLib.Base.ByteOrder (ofLE)

def parityBit (w : Words) : BitVec 64 := w.w0 &&& 1#64

def zeroBit (w : Words) : BitVec 64 := if w.orReduce = 0#64 then 1#64 else 0#64

theorem low_mod_two (w : Words) : ofLE w.bytes % 2 = w.w0.toNat % 2 := by
  rw [ofLE_words]
  unfold Words.value
  simp [Nat.add_mod, Nat.mul_mod, Crypto.X25519.Add.B]

theorem parity_word (w : Words) : parityBit w = BitVec.ofNat 64 ((ofLE w.bytes % 2 == 1).toNat) := by
  rw [low_mod_two, ← BitVec.toNat_inj]
  simp only [parityBit, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
  rw [show 1 = 2 ^ 1 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  change w.w0.toNat % 2 = ((w.w0.toNat % 2 == 1).toNat) % 2 ^ 64
  have bound := Nat.mod_lt w.w0.toNat (by decide : 0 < 2)
  generalize w.w0.toNat % 2 = parity at bound ⊢
  interval_cases parity <;> decide +kernel

theorem zero_word (w : Words) : zeroBit w = BitVec.ofNat 64 ((ofLE w.bytes == 0).toNat) := by
  have same : (w.orReduce = 0#64) ↔ ofLE w.bytes = 0 := Crypto.BlsFp2SignBit.zero_reduce w
  by_cases z : w.orReduce = 0#64
  · have test : (ofLE w.bytes == 0) = true := beq_iff_eq.mpr (same.mp z)
    rw [zeroBit, if_pos z, test]
    rfl
  · have test : (ofLE w.bytes == 0) = false :=
      Bool.eq_false_iff.mpr (fun yes => z (same.mpr (beq_iff_eq.mp yes)))
    rw [zeroBit, if_neg z, test]
    rfl

private theorem masked (v : BitVec 64) (b : Bool) :
    v &&& BitVec.ofNat 64 b.toNat = (v &&& 1#64) &&& BitVec.ofNat 64 b.toNat := by
  cases b <;> simp [BitVec.and_assoc]

private theorem bool_combine (a b c : Bool) :
    BitVec.ofNat 64 a.toNat ||| (BitVec.ofNat 64 b.toNat &&& BitVec.ofNat 64 c.toNat) =
      BitVec.ofNat 64 (a || (b && c)).toNat := by
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem combine (low high : Words) :
    parityBit low ||| (high.w0 &&& zeroBit low) =
      BitVec.ofNat 64 (((ofLE low.bytes % 2 == 1) ||
        ((ofLE low.bytes == 0) && (ofLE high.bytes % 2 == 1))).toNat) := by
  rw [parity_word low, zero_word, masked]
  change _ ||| (parityBit high &&& _) = _
  rw [parity_word high, bool_combine, Bool.and_comm]

end Crypto.BlsFp2Sgn0
