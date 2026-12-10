import Proofs.BlsG1InSubgroup.Comparison

namespace Crypto.BlsG1InSubgroup

/-- Process the high bits before the last bit, as in the native scalar loop. -/
def highFirst [AddMonoid G] (p : G) (k : Nat) : G :=
  if h : k = 0 then 0 else
    let acc := highFirst p (k / 2)
    if k % 2 = 0 then acc + acc else acc + acc + p
termination_by k
decreasing_by omega

/-- Process the last bit while recursively doubling the base, as in EthLib. -/
def lowFirst [AddMonoid G] (p : G) (k : Nat) : G :=
  if h : k = 0 then 0 else
    let half := lowFirst (p + p) (k / 2)
    if k % 2 = 1 then p + half else half
termination_by k
decreasing_by omega

theorem highFirst_eq_smul [AddMonoid G] (p : G) (k : Nat) : highFirst p k = k • p := by
  unfold highFirst
  split
  · subst k
    simp
  · rename_i nonzero
    rw [highFirst_eq_smul]
    split
    · rename_i even
      have bits : k / 2 + k / 2 = k := by omega
      exact (add_nsmul p (k / 2) (k / 2)).symm.trans (congrArg (· • p) bits)
    · rename_i odd
      have bits : k / 2 + k / 2 + 1 = k := by omega
      calc
        (k / 2) • p + (k / 2) • p + p = (k / 2 + k / 2) • p + (1 : Nat) • p := by
          rw [add_nsmul,one_nsmul]
        _ = (k / 2 + k / 2 + 1) • p := (add_nsmul _ _ _).symm
        _ = k • p := congrArg (· • p) bits
termination_by k
decreasing_by omega

theorem lowFirst_eq_smul [AddCommMonoid G] (p : G) (k : Nat) : lowFirst p k = k • p := by
  unfold lowFirst
  split
  · subst k
    simp
  · rename_i nonzero
    rw [lowFirst_eq_smul, nsmul_add, ← add_nsmul]
    split
    · rename_i odd
      have bits : 1 + (k / 2 + k / 2) = k := by omega
      calc
        p + (k / 2 + k / 2) • p = (1 : Nat) • p + (k / 2 + k / 2) • p := by rw [one_nsmul]
        _ = (1 + (k / 2 + k / 2)) • p := (add_nsmul _ _ _).symm
        _ = k • p := congrArg (· • p) bits
    · rename_i even
      have bits : k / 2 + k / 2 = k := by omega
      exact congrArg (· • p) bits
termination_by k
decreasing_by omega

theorem scalar_order [AddCommMonoid G] (p : G) (k : Nat) :
    highFirst p k = lowFirst p k := (highFirst_eq_smul p k).trans (lowFirst_eq_smul p k).symm

end Crypto.BlsG1InSubgroup
