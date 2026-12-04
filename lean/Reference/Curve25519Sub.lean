import EthLib.Base.Proofs.ByteOrder
import Mathlib.Data.Nat.ModEq

namespace Crypto.Reference.Curve25519Sub

open EthLib.Base.ByteOrder (ofLE)

abbrev FieldElement := Vector UInt8 32

def modulus : Nat := 2 ^ 255 - 19

def wordBound : Nat := 2 ^ 256

/-- The mathematical field subtraction on unrestricted little-endian representatives. -/
def differenceReference (a b : FieldElement) : Nat :=
  (ofLE a + modulus - ofLE b % modulus) % modulus

/-- Either entry may return any 256-bit representative of the field difference. -/
def RepresentsDifference (a b out : FieldElement) : Prop :=
  ofLE out % modulus = differenceReference a b

/-- The representative selected by the native routines. A borrow subtracts
    38 after restoring the missing multiple of 2^256. A second borrow
    selects the representative obtained by restoring that multiple again. -/
def foldedDifference (a b : Nat) : Nat :=
  if b ≤ a then a - b
  else if b - a ≤ wordBound - 38 then wordBound - (b - a) - 38
  else 2 * wordBound - (b - a) - 76

theorem wordBound_modulus : wordBound = 2 * modulus + 38 := by decide +kernel

theorem foldedDifference_bound {a b : Nat} (ha : a < wordBound) (_hb : b < wordBound) :
    foldedDifference a b < wordBound := by
  have wide : 76 < wordBound := by decide +kernel
  by_cases order : b ≤ a
  · simp [foldedDifference, order]
    omega
  · by_cases once : b - a ≤ wordBound - 38
    · simp [foldedDifference, order, once]
      omega
    · simp [foldedDifference, order, once]
      omega

theorem foldedDifference_multiple {a b : Nat} (_ha : a < wordBound) (hb : b < wordBound) :
    ∃ carry : Nat, foldedDifference a b + b = a + carry * modulus := by
  have wide : 76 < wordBound := by decide +kernel
  have step := wordBound_modulus
  by_cases order : b ≤ a
  · refine ⟨0, ?_⟩
    simp [foldedDifference, order, Nat.sub_add_cancel order]
  · by_cases once : b - a ≤ wordBound - 38
    · refine ⟨2, ?_⟩
      simp [foldedDifference, order, once]
      omega
    · refine ⟨4, ?_⟩
      simp [foldedDifference, order, once]
      omega

theorem foldedDifference_reference (a b : FieldElement) :
    foldedDifference (ofLE a) (ofLE b) < wordBound ∧
      foldedDifference (ofLE a) (ofLE b) % modulus = differenceReference a b := by
  have ha := EthLib.Base.ByteOrder.ofLE_lt a
  have hb := EthLib.Base.ByteOrder.ofLE_lt b
  change ofLE a < wordBound at ha
  change ofLE b < wordBound at hb
  refine ⟨foldedDifference_bound ha hb, ?_⟩
  obtain ⟨carry, relation⟩ := foldedDifference_multiple ha hb
  have folded : Nat.ModEq modulus (foldedDifference (ofLE a) (ofLE b) + ofLE b) (ofLE a) := by
    change (foldedDifference (ofLE a) (ofLE b) + ofLE b) % modulus = _
    rw [relation, Nat.mul_comm carry modulus, Nat.add_mul_mod_self_left]
  let residue := ofLE a + modulus - ofLE b % modulus
  have right : Nat.ModEq modulus (ofLE b) (ofLE b % modulus) := by
    change ofLE b % modulus = (ofLE b % modulus) % modulus
    rw [Nat.mod_mod]
  have ref : Nat.ModEq modulus (residue + ofLE b) (ofLE a) := by
    have cancel : ofLE b % modulus ≤ ofLE a + modulus := by
      have bounded := Nat.mod_lt (ofLE b) (by decide +kernel : 0 < modulus)
      omega
    have shifted := (Nat.ModEq.refl residue).add right
    have expanded : residue + ofLE b % modulus = ofLE a + modulus :=
      Nat.sub_add_cancel cancel
    rw [expanded] at shifted
    refine shifted.trans ?_
    change (ofLE a + modulus) % modulus = ofLE a % modulus
    simp
  exact Nat.ModEq.add_right_cancel' _ (folded.trans ref.symm)

end Crypto.Reference.Curve25519Sub
