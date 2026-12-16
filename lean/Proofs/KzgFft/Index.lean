import Proofs.KzgFft.Finish

set_option autoImplicit false
namespace Crypto.Kzg.Fft


variable {d k j i s : Nat}

theorem pow_fit (hk : k < 64) : 2^k < 2^64 := Nat.pow_lt_pow_right (by decide) hk

theorem word_nat (h : i < 2^64) : (BitVec.ofNat 64 i).toNat = i := Nat.mod_eq_of_lt h

theorem step_fit (total : d+(s+1) = k) (hk : k < 59)
    (hj : j < 2^s * 2^d) : j < 2^64 := by
  rw [← Nat.pow_add] at hj
  exact hj.trans (pow_fit (by omega))

theorem half_count (total : d+(s+1) = k) : 2^s * 2^d = 2^k / 2 := by
  rw [stageSize total,← Nat.mul_assoc,Nat.mul_comm (2^s) 2,Nat.mul_assoc]
  exact (Nat.mul_div_cancel_left _ (by decide : 0 < 2)).symm

theorem div_word (h : j < 2^64) (d : Nat) : BitVec.ofNat 64 j >>> d = BitVec.ofNat 64 (j / 2^d) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight,word_nat h,Nat.shiftRight_eq_div_pow,
    word_nat ((Nat.div_le_self _ _).trans_lt h)]

theorem left_word (i d : Nat) : BitVec.ofNat 64 i <<< d = BitVec.ofNat 64 (i * 2^d) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rw [BitVec.ofNat_mul]
  have e : BitVec.twoPow 64 d = BitVec.ofNat 64 (2^d) :=
    BitVec.eq_of_toNat_eq (BitVec.toNat_twoPow _ _)
  rw [e]

theorem one_left (d : Nat) : 1#64 <<< d = BitVec.ofNat 64 (2^d) := by
  simpa only [Nat.one_mul] using left_word 1 d

theorem mask_word (h : j < 2^64) (hd : d < 64) :
    BitVec.ofNat 64 j &&& (BitVec.ofNat 64 (2^d) - 1#64) = BitVec.ofNat 64 (j % 2^d) := by
  have pos : 1 ≤ 2^d := Nat.two_pow_pos d
  have bound := pow_fit hd
  have rest := Nat.mod_lt j pos
  rw [show (1#64) = BitVec.ofNat 64 1 by rfl,BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) pos]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and,word_nat h,word_nat (show 2^d-1 < 2^64 by omega),
    Nat.and_two_pow_sub_one_eq_mod,word_nat (rest.trans bound)]

theorem low_word (h : j < 2^64) (hd : d < 64) :
    ((BitVec.ofNat 64 j >>> d) <<< (d+1)) + (BitVec.ofNat 64 j &&& ((1#64 <<< d)-1#64)) =
      BitVec.ofNat 64 (low (2^d) j) := by
  rw [div_word h,left_word,one_left,mask_word h hd,Nat.pow_succ',Nat.mul_comm (j / 2^d),
    low,BitVec.ofNat_add]

theorem high_word (d j : Nat) :
    BitVec.ofNat 64 (low (2^d) j) + (1#64 <<< d) = BitVec.ofNat 64 (high (2^d) j) := by
  rw [one_left,high,BitVec.ofNat_add]

theorem twiddle_word (m : Nat) (h : j < 2^64) (hd : d < 64) :
    BitVec.ofNat 64 m * (BitVec.ofNat 64 j &&& ((1#64 <<< d)-1#64)) = BitVec.ofNat 64 (twiddle m (2^d) j) := by
  rw [one_left,mask_word h hd,twiddle,BitVec.ofNat_mul]

theorem inverse_word (hk : k < 64) (hi : i < 2^k) :
    (BitVec.ofNat 64 (2^k) - BitVec.ofNat 64 i) &&& (BitVec.ofNat 64 (2^k) - 1#64) = BitVec.ofNat 64 (rootIndex (2^k) i true) := by
  have bound := pow_fit hk
  rw [BitVec.ofNat_sub_ofNat_of_le _ _ (hi.trans bound) hi.le,
    mask_word (show 2^k-i < 2^64 by omega) hk]
  rfl

theorem shift_count (hd : d < 64) : ((BitVec.ofNat 64 d).setWidth 6).toNat = d := by
  simp only [BitVec.toNat_setWidth,word_nat (show d < 2^64 by omega)]
  exact Nat.mod_eq_of_lt hd

#print axioms low_word
#print axioms inverse_word
end Crypto.Kzg.Fft
