import Proofs.BlsXmd.Layout

set_option autoImplicit false
namespace Crypto.BlsXmd

abbrev Word := BitVec 64

/-- The order matches the checked entry. The two overflow exits precede
the load of the scratch header. -/
inductive Path where
  | length | counts | fixed | scratch | output | expand
  deriving DecidableEq

def path (m d n w u : Word) : Path :=
  if n.toNat > maxLength then .length
  else if (m+d).toNat < d.toNat then .counts
  else if (m+d+4096).toNat < 4096 then .fixed
  else if w.toNat < (m+d+4096).toNat then .scratch
  else if u.toNat < (n+24).toNat then .output
  else .expand

def Path.code : Path → Word
  | .length => 11
  | .expand => 0
  | _ => 1

variable (m d n w u : Word)

theorem carry_right (a b : Word) :
    (a+b).toNat < b.toNat ↔ 2^64 ≤ a.toNat + b.toNat := by
  rw [BitVec.toNat_add]
  by_cases h : a.toNat + b.toNat < 2^64
  · rw [Nat.mod_eq_of_lt h];omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem carry_left (a b : Word) :
    a.toNat + b.toNat ≥ 2^64 ↔ (a+b).toNat < a.toNat := by
  rw [BitVec.add_comm,carry_right,Nat.add_comm]

theorem carry_fixed : (m+d+4096).toNat < 4096 ↔ 2^64 ≤ (m+d).toNat + 4096 :=
  carry_right (m+d) (4096#64)

theorem counts_exact (ok : ¬ (m+d).toNat < d.toNat) :
    (m+d).toNat = m.toNat+d.toNat := by
  rw [carry_right] at ok
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]

theorem required_exact (a : ¬ (m+d).toNat < d.toNat) (b : ¬ (m+d+4096).toNat < 4096) :
    (m+d+4096).toNat = required m.toNat d.toNat := by
  rw [carry_fixed] at b
  rw [BitVec.toNat_add,show (4096 : Word).toNat = 4096 from rfl,Nat.mod_eq_of_lt (by omega),
      counts_exact m d a]
  unfold required
  omega

theorem length_exact (ok : n.toNat ≤ maxLength) :
    (n+24).toNat = 24+n.toNat := by
  unfold maxLength at ok
  rw [BitVec.toNat_add,show (24 : Word).toNat = 24 from rfl,Nat.mod_eq_of_lt (by omega),Nat.add_comm]

theorem path_status :
    (path m d n w u).code = status m.toNat d.toNat n.toNat w.toNat u.toNat := by
  unfold path status
  split
  · rfl
  next hn =>
    have fail (h : w.toNat < required m.toNat d.toNat) :
        (if w.toNat < required m.toNat d.toNat ∨ u.toNat < 24 + n.toNat then 1 else 0 : Word) = 1 :=
      if_pos (Or.inl h)
    split
    next hc =>
      rw [fail (by rw [carry_right] at hc;unfold required;omega)]
      rfl
    next hc =>
      split
      next hf =>
        rw [fail (by rw [carry_fixed,counts_exact m d hc] at hf;unfold required;omega)]
        rfl
      next hf =>
        rw [required_exact m d hc hf,length_exact n (by omega)]
        split
        next hw => rw [fail hw];rfl
        next hw =>
          split
          next hu => rw [if_pos (Or.inr hu)];rfl
          next hu => rw [if_neg (by omega)];rfl

theorem admitted :
    path m d n w u = .expand ↔
      n.toNat ≤ maxLength ∧ required m.toNat d.toNat ≤ w.toNat ∧ 24+n.toNat ≤ u.toNat := by
  have code : ∀ p : Path, p = .expand ↔ p.code = 0 := by
    intro p
    cases p <;> decide
  rw [code,path_status]
  unfold status
  split
  · exact iff_of_false (by decide) (by omega)
  · split
    · exact iff_of_false (by decide) (by omega)
    · exact iff_of_true rfl (by omega)

theorem length_only :
    path m d n w u = .length ↔ maxLength < n.toNat := by
  unfold path
  split
  next h => exact iff_of_true rfl h
  next h => exact iff_of_false (by repeat' first | split | exact fun h => Path.noConfusion h) h

#print axioms carry_right
#print axioms carry_left
#print axioms carry_fixed
#print axioms counts_exact
#print axioms required_exact
#print axioms length_exact
#print axioms path_status
#print axioms admitted
#print axioms length_only

end Crypto.BlsXmd
