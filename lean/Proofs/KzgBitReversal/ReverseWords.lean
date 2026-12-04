import Proofs.KzgBitReversal.ReverseLoop
import Init.Data.BitVec.Bitblast

namespace Crypto.KzgBitReversal

abbrev Word := BitVec 64

def appendBit (source accumulator : Word) : Word :=
  (accumulator <<< (1 : Nat)) ||| (source &&& 1#64)

theorem append_bit_add (source accumulator : Word) :
    appendBit source accumulator = accumulator * 2 + (source &&& 1#64) := by
  have h : accumulator <<< (1 : Nat) = accumulator * 2 := BitVec.shiftLeft_eq_mul_twoPow _ _
  rw [appendBit, ← h, BitVec.add_eq_or_of_and_eq_zero]
  ext i
  by_cases hi : i = 0 <;> simp [hi, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and]

theorem lower_bit (source : Nat) (fits : source < 2 ^ 64) :
    (BitVec.ofNat 64 source) &&& 1#64 = BitVec.ofNat 64 (source % 2) := by
  apply BitVec.eq_of_toNat_eq
  have last := Nat.mod_lt source (by decide : 0 < 2)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change source &&& 1 = (source % 2) % (2 ^ 64)
  rw [Nat.and_one_is_mod]
  exact (Nat.mod_eq_of_lt (show source % 2 < 2 ^ 64 by omega)).symm

theorem shift_one (source : Nat) (fits : source < 2 ^ 64) :
    BitVec.ofNat 64 source >>> (1 : Nat) = BitVec.ofNat 64 (source / 2) := by
  apply BitVec.eq_of_toNat_eq
  have smaller : source / 2 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.div_le_self source 2) fits
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, Nat.shiftRight_eq_div_pow]
  change source / 2 = (source / 2) % (2 ^ 64)
  exact (Nat.mod_eq_of_lt smaller).symm

def reverseWordLoop : Nat → Word → Word → Word
  | 0, _, accumulator => accumulator
  | n + 1, source, accumulator => reverseWordLoop n (source >>> (1 : Nat)) (appendBit source accumulator)

theorem reverse_word_loop (n source accumulator : Nat) (fits : source < 2 ^ 64) :
    reverseWordLoop n (BitVec.ofNat 64 source) (BitVec.ofNat 64 accumulator) =
      BitVec.ofNat 64 (reverseLoop n source accumulator) := by
  induction n generalizing source accumulator with
  | zero => rfl
  | succ n ih =>
    rw [reverseWordLoop, shift_one source fits, append_bit_add, lower_bit source fits,
      BitVec.mul_comm (BitVec.ofNat 64 accumulator) 2]
    change reverseWordLoop n (BitVec.ofNat 64 (source / 2))
      (BitVec.ofNat 64 2 * BitVec.ofNat 64 accumulator + BitVec.ofNat 64 (source % 2)) = _
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, reverseLoop]
    exact ih _ _ (Nat.lt_of_le_of_lt (Nat.div_le_self source 2) fits)

end Crypto.KzgBitReversal
