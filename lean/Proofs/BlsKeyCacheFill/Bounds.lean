import Proofs.BlsKeyCacheFill.Request

namespace Crypto.BlsKeyCacheFill

abbrev Word := BitVec 64

/-- All three wrappers first test the carry and then the sum against the
    capacity, skipping the second comparison on overflow. -/
def clipped (first count cap : Word) :=
  if first + count < first then cap
  else if first + count ≤ cap then first + count else cap

theorem wraps (a b : Word) : a + b < a ↔ 2^64 ≤ a.toNat + b.toNat := by
  rw [BitVec.lt_def, BitVec.toNat_add]
  have ha := a.isLt
  have hb := b.isLt
  by_cases h : a.toNat + b.toNat < 2^64
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

theorem clipped_value (a b cap : Word) :
    (clipped a b cap).toNat = limit a.toNat b.toNat cap.toNat := by
  unfold clipped
  simp only [wraps]
  split
  · rename_i h
    exact (overflow_limit cap.isLt h).symm
  · rename_i h
    have sum : (a+b).toNat = a.toNat+b.toNat := by
      rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]
    unfold limit
    split
    · rename_i hle
      rw [← sum,Nat.min_eq_left (BitVec.le_def.mp hle)]
    · rename_i hn
      rw [← sum,Nat.min_eq_right (by rw [BitVec.le_def] at hn; omega)]

theorem read_stop (m : Arm64.Memory) (a : Args) :
    clipped (m.read64 a.firstPtr) (m.read64 a.countPtr) (m.read64 (a.cache+24#64)) =
      BitVec.ofNat 64 (Request.read m a).stop := by
  unfold Request.stop Request.read
  simp only [← clipped_value, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem Request.read_stop_fits (m : Arm64.Memory) (a : Args) : (read m a).stop < 2^64 :=
  lt_of_le_of_lt (Nat.min_le_right _ _) (m.read64 (a.cache+24#64)).isLt

theorem Request.read_first_fits (m : Arm64.Memory) (a : Args) : (read m a).first < 2^64 :=
  (m.read64 a.firstPtr).isLt

end Crypto.BlsKeyCacheFill
