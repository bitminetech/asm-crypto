import EthLib.Base.Proofs.ByteOrder

namespace Crypto.X25519.Add

open EthLib.Base.ByteOrder (ofLE)

abbrev FieldElement := Vector UInt8 32

def modulus : Nat := 2 ^ 255 - 19

def sumReference (a b : FieldElement) : Nat :=
  (ofLE a + ofLE b) % modulus

/-- The routine permits any 256-bit representative of the reference field value. -/
def RepresentsSum (a b out : FieldElement) : Prop :=
  ofLE out % modulus = sumReference a b

abbrev wordBound : Nat := 2 ^ 256

def foldCarry (n : Nat) : Nat :=
  n % wordBound + 38 * (n / wordBound)

theorem foldCarry_residue (n : Nat) : foldCarry n % modulus = n % modulus := by
  have modulus_step : wordBound = 38 + 2 * modulus := by decide
  have h : foldCarry n + modulus * (2 * (n / wordBound)) = n := by
    calc
      _ = n % wordBound + (38 + 2 * modulus) * (n / wordBound) := by
        unfold foldCarry
        rw [Nat.add_mul]
        ac_rfl
      _ = n % wordBound + wordBound * (n / wordBound) := by
        exact congrArg (fun m => n % wordBound + m * (n / wordBound)) modulus_step.symm
      _ = n := Nat.mod_add_div n wordBound
  conv => rhs; rw [← h]
  exact (Nat.add_mul_mod_self_left _ _ _).symm

theorem foldCarry_twice_bound (n : Nat) (h : n < 2 * wordBound) :
    foldCarry (foldCarry n) < wordBound := by
  have firstMod := Nat.mod_lt n (by decide : 0 < wordBound)
  have firstDiv : n / wordBound < 2 := (Nat.div_lt_iff_lt_mul (by decide : 0 < wordBound)).2 h
  have firstBound : foldCarry n < wordBound + 38 := by
    unfold foldCarry
    omega
  by_cases below : foldCarry n < wordBound
  · change foldCarry n % wordBound + 38 * (foldCarry n / wordBound) < wordBound
    simpa only [Nat.mod_eq_of_lt below, Nat.div_eq_of_lt below, Nat.mul_zero, Nat.add_zero] using below
  · have size : 76 < wordBound := by decide
    have lowBounds : wordBound ≤ foldCarry n ∧ foldCarry n < 2 * wordBound := by
      exact ⟨Nat.le_of_not_gt below, by omega⟩
    have div : foldCarry n / wordBound = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using lowBounds.1
      · simpa using lowBounds.2
    have split := Nat.mod_add_div (foldCarry n) wordBound
    rw [div, Nat.mul_one] at split
    change foldCarry n % wordBound + 38 * (foldCarry n / wordBound) < wordBound
    rw [div]
    omega

theorem folded_sum_reference (a b : FieldElement) :
    let sum := ofLE a + ofLE b
    foldCarry (foldCarry sum) < wordBound ∧ foldCarry (foldCarry sum) % modulus = sumReference a b := by
  have ha := EthLib.Base.ByteOrder.ofLE_lt a
  have hb := EthLib.Base.ByteOrder.ofLE_lt b
  change ofLE a < wordBound at ha
  change ofLE b < wordBound at hb
  exact ⟨foldCarry_twice_bound _ (by omega), by rw [foldCarry_residue, foldCarry_residue, sumReference]⟩

end Crypto.X25519.Add
