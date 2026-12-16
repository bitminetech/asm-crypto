import Proofs.KzgFft.Pair

namespace Crypto.Kzg.Fft
open EthLib.Cryptography.Kzg (stage_product_lt)

variable {m n h i j : Nat}

/-- Each slot belongs to exactly one of the m*h pairs. -/
def ordinal (h i : Nat) := h * (i / (2*h)) + (i % (2*h)) % h

theorem ordinal_low (hh : 0 < h) (j : Nat) : ordinal h (low h j) = j := by
  obtain ⟨q,r⟩ := low_coords hh j
  rw [ordinal,q,r,Nat.mod_mod,Nat.div_add_mod]

theorem ordinal_high (hh : 0 < h) (j : Nat) : ordinal h (high h j) = j := by
  obtain ⟨q,r⟩ := high_coords hh j
  rw [ordinal,q,r,Nat.add_mod_right,Nat.mod_mod,Nat.div_add_mod]

theorem ordinal_lt (size : n = m * (2*h)) (hi : i < n) : ordinal h i < m*h := by
  subst n
  have hh : 0 < h := Nat.pos_of_ne_zero fun e => by simp [e] at hi
  exact stage_product_lt hi (Nat.mod_lt _ hh)

theorem member (hh : 0 < h) (i : Nat) :
    i = low h (ordinal h i) ∨ i = high h (ordinal h i) := by
  have hr := Nat.mod_lt (i % (2*h)) hh
  have hq : ordinal h i / h = i / (2*h) := by
    rw [ordinal,Nat.add_comm,Nat.add_mul_div_left _ _ hh,Nat.div_eq_of_lt hr,Nat.zero_add]
  have rem : ordinal h i % h = (i % (2*h)) % h := by
    rw [ordinal,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  rw [high,low,hq,rem]
  have eq := Nat.div_add_mod i (2*h)
  have lt := Nat.mod_lt i (by omega : 0 < 2*h)
  by_cases e : i % (2*h) < h
  · rw [Nat.mod_eq_of_lt e]
    exact .inl eq.symm
  · have a : i % (2*h) % h = i % (2*h) - h := by
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt e),Nat.mod_eq_of_lt (by omega)]
    rw [a]
    right
    omega

theorem other (hh : 0 < h) (p : i ≠ low h j) (q : i ≠ high h j) : ordinal h i ≠ j := by
  intro e
  exact (e ▸ member hh i : i = low h j ∨ i = high h j).elim p q

end Crypto.Kzg.Fft
