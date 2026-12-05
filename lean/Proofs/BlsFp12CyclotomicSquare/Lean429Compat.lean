module

public import Mathlib.Data.Nat.Basic
public import Mathlib.Algebra.Group.Basic

@[expose] public section

set_option autoImplicit false

theorem ite_eq_left {α : Type} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {α : Type} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

namespace Nat

def powModFuel (b m : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel + 1, e =>
    let h := powModFuel b m fuel (e / 2)
    let sq := h * h % m
    if e % 2 = 0 then sq else b * sq % m

/-- Backport the executable modular power used by the pinned EthLib proof certificates. -/
def powMod (b e m : Nat) : Nat :=
  powModFuel b m (e.log2 + 1) e

private theorem pow_mod_fuel (b m fuel e : Nat) (fits : e < 2 ^ fuel) :
    powModFuel b m fuel e = b ^ e % m := by
  induction fuel generalizing e with
  | zero =>
    have zero : e = 0 := by simpa using fits
    subst e
    rfl
  | succ fuel ih =>
    have halfFits : e / 2 < 2 ^ fuel := by
      rw [Nat.pow_succ] at fits
      omega
    simp only [powModFuel, ih (e / 2) halfFits]
    have sq : (b ^ (e / 2) % m * (b ^ (e / 2) % m)) % m = b ^ (2 * (e / 2)) % m := by
      rw [← Nat.mul_mod, Nat.mul_comm 2, Nat.pow_mul, Nat.pow_succ, Nat.pow_one]
    rw [sq]
    split
    · next even =>
      exact congrArg (fun index : Nat => b ^ index % m) (by omega)
    · next odd =>
      calc
        b * (b ^ (2 * (e / 2)) % m) % m = b * b ^ (2 * (e / 2)) % m := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        _ = b ^ e % m := by
          rw [← pow_succ']
          exact congrArg (fun index : Nat => b ^ index % m) (by omega)

theorem powMod_def (b e m : Nat) : powMod b e m = b ^ e % m :=
  pow_mod_fuel b m _ e (by
    by_cases e0 : e = 0
    · subst e; decide
    · exact (Nat.log2_lt e0).mp (Nat.lt_succ_self _))

end Nat
