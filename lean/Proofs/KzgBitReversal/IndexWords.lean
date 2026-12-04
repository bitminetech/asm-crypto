import Reference.KzgBitReversal

namespace Crypto.KzgBitReversal

theorem pow_word_clz (bits : Nat) (fits : bits < 64) :
    (BitVec.ofNat 64 (2 ^ bits)).clz.toNat = 63 - bits := by
  let n := BitVec.ofNat 64 (2 ^ bits)
  have value : n.toNat = 2 ^ bits := Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) fits)
  have nonzero : n ≠ 0#64 := by
    intro h
    have positive : 0 < 2 ^ bits := Nat.pow_pos (by decide)
    rw [h] at value
    change 0 = 2 ^ bits at value
    omega
  have clz_bound : n.clz.toNat < 64 := (BitVec.clz_lt_iff_ne_zero.mpr nonzero)
  have test := BitVec.getLsbD_true_clz_of_ne_zero (by decide : 0 < 64) nonzero
  change (BitVec.ofNat 64 (2 ^ bits)).getLsbD (63 - n.clz.toNat) = true at test
  simp only [BitVec.getLsbD_ofNat, Nat.testBit_two_pow, Bool.and_eq_true, decide_eq_true_eq] at test
  change n.clz.toNat = _
  omega

theorem reverse_word (bits : Nat) (fits : bits ≤ 64) (i : Index bits) :
    (BitVec.ofNat 64 i.val).reverse >>> (64 - bits) = BitVec.ofNat 64 (reversed bits i).val := by
  apply BitVec.eq_of_getLsbD_eq
  intro j valid
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_ofNat]
  rw [BitVec.getLsbD_ofNat]
  change _ = (decide (j < 64) && (BitVec.ofNat bits i.val).reverse.getLsbD j)
  rw [BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  by_cases inside : j < bits
  · have atWord : 64 - bits + j < 64 := by omega
    have source : 64 - 1 - (64 - bits + j) = bits - 1 - j := by omega
    have within : bits - 1 - j < 64 := by omega
    have withinBits : bits - 1 - j < bits := by omega
    simp [atWord, valid, inside, source, within, withinBits, BitVec.getLsbD_ofNat]
  · have past : ¬64 - bits + j < 64 := by omega
    simp [past, inside]

end Crypto.KzgBitReversal
