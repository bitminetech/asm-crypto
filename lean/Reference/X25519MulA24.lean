import Reference.X25519AddField
import EthLib.Cryptography.X25519

namespace Crypto.X25519.MulA24

open Crypto.X25519.Add (FieldElement modulus wordBound foldCarry foldCarry_residue)
open EthLib.Base.ByteOrder (ofLE)

abbrev factor : Nat := 121665

abbrev Fp := EthLib.Cryptography.X25519.Fp

def fieldValue (a : FieldElement) : Fp :=
  Fin.ofNat EthLib.Cryptography.X25519.modulus (ofLE a)

def a24 : Fp := Fin.ofNat EthLib.Cryptography.X25519.modulus factor

/-- The coefficient is the one used in the pinned EthLib ladder. -/
theorem ladder_z2 (u : Fp) (bit : Bool) (before : EthLib.Cryptography.X25519.LadderState) :
    let state := EthLib.Cryptography.X25519.conditionalSwap (before.swap != bit) before
    let a := state.x2 + state.z2
    let b := state.x2 - state.z2
    let e := a * a - b * b
    (EthLib.Cryptography.X25519.ladderStep u bit before).z2 = e * (a * a + a24 * e) := by
  rfl

def representative (a : FieldElement) : Nat :=
  foldCarry (foldCarry (ofLE a * factor))

def reference (a : FieldElement) : FieldElement :=
  EthLib.Base.ByteOrder.toLE 32 (representative a)


def scaledReference (a : FieldElement) : Nat := (ofLE a * factor) % modulus

def RepresentsScale (a out : FieldElement) : Prop := ofLE out % modulus = scaledReference a

theorem first_fold_bound {n : Nat} (hn : n < factor * wordBound) :
    foldCarry n < wordBound + 38 * factor := by
  have rest := Nat.mod_lt n (by decide : 0 < wordBound)
  have quotient : n / wordBound < factor :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < wordBound)).mpr hn
  unfold foldCarry
  omega

theorem second_fold_bound {n : Nat} (hn : n < factor * wordBound) :
    foldCarry (foldCarry n) < wordBound := by
  have first := first_fold_bound hn
  have room : 38 * factor + 38 < wordBound := by decide
  by_cases small : foldCarry n < wordBound
  · unfold foldCarry at ⊢
    change foldCarry n % wordBound + 38 * (foldCarry n / wordBound) < wordBound
    rw [Nat.mod_eq_of_lt small, Nat.div_eq_of_lt small, Nat.mul_zero, Nat.add_zero]
    exact small
  · have div : foldCarry n / wordBound = 1 := by
      apply Nat.div_eq_of_lt_le
      · simpa using Nat.le_of_not_gt small
      · change foldCarry n < 2 * wordBound
        omega
    have split := Nat.mod_add_div (foldCarry n) wordBound
    rw [div, Nat.mul_one] at split
    change foldCarry n % wordBound + 38 * (foldCarry n / wordBound) < wordBound
    rw [div, Nat.mul_one]
    omega

theorem folded_scale_reference (a : FieldElement) :
    let n := ofLE a * factor
    foldCarry (foldCarry n) < wordBound ∧ foldCarry (foldCarry n) % modulus = scaledReference a := by
  have ha : ofLE a < wordBound := EthLib.Base.ByteOrder.ofLE_lt a
  refine ⟨second_fold_bound (by simp only [factor]; omega), ?_⟩
  simp only [foldCarry_residue, scaledReference]

end Crypto.X25519.MulA24
