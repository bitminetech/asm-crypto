import Proofs.Ed25519PointDecode.Reference

namespace Crypto.Ed25519.PointDecode

open PointEncode (prime)

def limbBound : Nat := 2 ^ 64
def topBound : Nat := 2 ^ 63

def assemble (a b c d : Nat) : Nat :=
  a + limbBound * b + limbBound ^ 2 * c + limbBound ^ 3 * d

/-- The sign bit is stored separately from the top word of the ordinate. -/
theorem split_top (a b c d : BitVec 64) :
    assemble a.toNat b.toNat c.toNat d.toNat / 2 ^ 255 = (d >>> 63).toNat ∧
    assemble a.toNat b.toNat c.toNat d.toNat % 2 ^ 255 =
      assemble a.toNat b.toNat c.toNat ((d <<< 1) >>> 1).toNat := by
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  have low : ((d <<< 1) >>> 1).toNat = d.toNat % 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft]
    omega
  rw [low, BitVec.toNat_ushiftRight]
  unfold assemble limbBound
  omega

/-- Comparison with p factors into the three all-ones words and the low-word cutoff. -/
theorem rejects_range {a b c d : Nat}
    (ha : a < limbBound) (hb : b < limbBound) (hc : c < limbBound) (hd : d < topBound) :
    prime ≤ assemble a b c d ↔
      b = limbBound - 1 ∧ c = limbBound - 1 ∧ d = topBound - 1 ∧ limbBound - 19 ≤ a := by
  unfold assemble limbBound topBound prime at *
  omega

theorem all_lower_ones (a b : BitVec 64) :
    a &&& b = (-1#64) ↔ a = (-1#64) ∧ b = (-1#64) := by
  rw [BitVec.neg_one_eq_allOnes]
  constructor
  · intro h
    apply And.intro <;> apply BitVec.eq_of_getLsbD_eq <;> intro i
    all_goals
      by_cases hi : i < 64
      · have atBit := congrArg (fun a : BitVec 64 => a.getLsbD i) h
        simp only [BitVec.getLsbD_and, BitVec.getLsbD_allOnes, hi, decide_true] at atBit ⊢
        cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> simp_all
      · rw [BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt hi),
          BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt hi)]
        intro _
        rfl
  · rintro ⟨rfl, rfl⟩
    decide +kernel

theorem doubled_top_word (a : BitVec 64) (valid : a.toNat < 2 ^ 63) :
    a + a = (-2#64) ↔ a.toNat = 2 ^ 63 - 1 := by
  have width : (-2#64).toNat = 2 ^ 64 - 2 := by decide +kernel
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_add, width, Nat.mod_eq_of_lt (by omega)] at hn
    omega
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, width, Nat.mod_eq_of_lt (by omega)]
    omega

end Crypto.Ed25519.PointDecode
