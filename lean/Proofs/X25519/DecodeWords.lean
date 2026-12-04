import Proofs.X25519Add.FieldLayout
import Proofs.ChaCha20.KernelBV
import Proofs.X25519.ScalarBits

namespace Crypto.X25519

open Crypto.X25519.Add (Word Words B ofLE_words)

def clampWords (x : Words) : Words :=
  { x with
    low := x.low &&& 0xfffffffffffffff8#64
    high := (x.high &&& 0x7fffffffffffffff#64) ||| 0x4000000000000000#64 }

def maskCoordinateWords (x : Words) : Words :=
  { x with high := x.high &&& 0x7fffffffffffffff#64 }

private theorem clearLowBits (w : Word) :
    (w &&& 0xfffffffffffffff8#64).toNat = w.toNat / 8 * 8 := by
  have exactMask : w &&& 0xfffffffffffffff8#64 = (w >>> (3 : Nat)) <<< (3 : Nat) := by bv_kernel
  rw [exactMask, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  have bound := w.isLt
  change w.toNat / 8 * 8 < 2 ^ 64
  omega

private theorem clearHighBit (w : Word) :
    (w &&& 0x7fffffffffffffff#64).toNat = w.toNat % 2 ^ 63 := by
  simpa only [BitVec.toNat_and] using (Nat.and_two_pow_sub_one_eq_mod w.toNat 63)

set_option maxRecDepth 4096 in
private theorem clampHighWord (w : Word) :
    ((w &&& 0x7fffffffffffffff#64) ||| 0x4000000000000000#64).toNat =
      w.toNat % 2 ^ 62 + 2 ^ 62 := by
  let peak := 0x4000000000000000#64
  let lower := 0x3fffffffffffffff#64
  have highMask : 0x7fffffffffffffff#64 = lower ||| peak := by decide +kernel
  have truncate : (w &&& 0x7fffffffffffffff#64) ||| peak = (w &&& lower) ||| peak := by
    rw [highMask, BitVec.and_or_distrib_left, BitVec.or_assoc]
    have absorption (x y : Word) : (x &&& y) ||| y = y := by
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> rfl
    rw [absorption]
  have disjoint : (w &&& lower) &&& peak = 0#64 := by
    rw [BitVec.and_assoc]
    have concrete : lower &&& peak = 0#64 := by decide +kernel
    rw [concrete, BitVec.and_zero]
  have exactMask := truncate.trans (BitVec.add_eq_or_of_and_eq_zero _ _ disjoint).symm
  change (w &&& 0x7fffffffffffffff#64 ||| peak).toNat = _
  have low : (w &&& 0x3fffffffffffffff#64).toNat = w.toNat % 2 ^ 62 := by
    simpa only [BitVec.toNat_and] using (Nat.and_two_pow_sub_one_eq_mod w.toNat 62)
  have bound := Nat.mod_lt w.toNat (by decide : 0 < 2 ^ 62)
  have fits : w.toNat % 2 ^ 62 + (0x4000000000000000#64).toNat < 2 ^ 64 := by
    change w.toNat % 2 ^ 62 + 2 ^ 62 < 2 ^ 64
    omega
  rw [exactMask, BitVec.toNat_add]
  change ((w &&& 0x3fffffffffffffff#64).toNat + (0x4000000000000000#64).toNat) % 2 ^ 64 = _
  rw [low, Nat.mod_eq_of_lt fits]
  rfl

theorem maskCoordinateWords_value (words : Words) :
    (maskCoordinateWords words).value = decodeU words.bytes := by
  rw [decodeU, ofLE_words]
  simp only [maskCoordinateWords, Words.value, clearHighBit, B, Nat.reducePow]
  have lo := words.low.isLt
  have ml := words.midLow.isLt
  have mh := words.midHigh.isLt
  change words.low.toNat + 2 ^ 64 * words.midLow.toNat + 2 ^ 128 * words.midHigh.toNat +
      2 ^ 192 * (words.high.toNat % 2 ^ 63) =
    (words.low.toNat + 2 ^ 64 * words.midLow.toNat + 2 ^ 128 * words.midHigh.toNat +
      2 ^ 192 * words.high.toNat) % 2 ^ 255
  omega

theorem clampWords_value (words : Words) : (clampWords words).value = decodeScalar words.bytes := by
  rw [decodeScalar, ofLE_words]
  simp only [clampWords, Words.value, clearLowBits, clampHighWord, B, Nat.reducePow]
  have lo := words.low.isLt
  have ml := words.midLow.isLt
  have mh := words.midHigh.isLt
  change words.low.toNat / 8 * 8 + 2 ^ 64 * words.midLow.toNat + 2 ^ 128 * words.midHigh.toNat +
      2 ^ 192 * (words.high.toNat % 2 ^ 62 + 2 ^ 62) =
    2 ^ 254 + 8 * (((words.low.toNat + 2 ^ 64 * words.midLow.toNat + 2 ^ 128 * words.midHigh.toNat +
      2 ^ 192 * words.high.toNat) / 8) % 2 ^ 251)
  omega

def wordAt (w : Words) (i : Fin 4) : Word :=
  match i.val with
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

theorem scalarLimb_wordAt (w : Words) (i : Fin 4) :
    scalarLimb w.value i.val = wordAt w i := by
  have lo := w.low.isLt
  have ml := w.midLow.isLt
  have mh := w.midHigh.isLt
  have hi := w.high.isLt
  have range := i.isLt
  have cases : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  apply BitVec.eq_of_toNat_eq
  rcases cases with h | h | h | h <;>
    simp only [scalarLimb, wordAt, h, BitVec.toNat_ofNat, Nat.mod_mod, Words.value, B, Nat.reducePow,
      Nat.reduceMul, Nat.div_one] <;>
    omega

theorem clampWords_limb (w : Words) (i : Fin 4) :
    scalarLimb (decodeScalar w.bytes) i.val = wordAt (clampWords w) i := by
  rw [← clampWords_value]
  exact scalarLimb_wordAt _ i

end Crypto.X25519
