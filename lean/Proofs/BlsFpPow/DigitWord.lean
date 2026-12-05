import Proofs.BlsFpPow.Digits

namespace Crypto.BlsFpPow

/-- The ABI groups sixteen four-bit digits in each little-endian word. -/
def exponentWord (e index : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (e >>> (64 * index))

theorem digit_from_word (e i : Nat) :
    ((exponentWord e (i / 16)) >>> (4 * i % 64)).toNat % 16 = digit e i := by
  let high := 64 * (i / 16)
  let low := 4 * (i % 16)
  have decompose : high + low = 4 * i := by
    unfold high low
    have equation := Nat.mod_add_div i 16
    omega
  have bounded : low + 4 ≤ 64 := by
    unfold low
    have fits := Nat.mod_lt i (by decide : 0 < 16)
    omega
  have rem : 4 * i % 64 = low := by
    have add := decompose.symm
    rw [add, Nat.add_mod, show high % 64 = 0 by simp [high], Nat.zero_add,
      Nat.mod_mod, Nat.mod_eq_of_lt (by omega : low < 64)]
  have scaled : 16 ^ i = 2 ^ high * 2 ^ low := by
    rw [← Nat.pow_add, decompose, Nat.pow_mul]
  have space : 64 = low + (64 - low) := by omega
  have divides : 16 ∣ 2 ^ (64 - low) := by
    change 2 ^ 4 ∣ 2 ^ (64 - low)
    exact Nat.pow_dvd_pow 2 (by omega)
  simp only [exponentWord, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  change ((e / 2 ^ high % 2 ^ 64) / 2 ^ (4 * i % 64)) % 16 = _
  rw [rem, space, Nat.pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ divides,
    Nat.div_div_eq_div_mul, digit, scaled]

end Crypto.BlsFpPow
