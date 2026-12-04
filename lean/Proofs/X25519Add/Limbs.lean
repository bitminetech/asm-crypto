import Proofs.Poly1305.Words
import Reference.X25519AddField

namespace Crypto.X25519.Add

open Crypto.Poly1305 (addWord addWord_value)
abbrev Word := BitVec 64
abbrev B : Nat := 2 ^ 64

structure Words where
  low : Word
  midLow : Word
  midHigh : Word
  high : Word

/-- Four little-endian limbs as the natural number read by the reference. -/
def Words.value (a : Words) : Nat :=
  a.low.toNat + B * a.midLow.toNat + B ^ 2 * a.midHigh.toNat + B ^ 3 * a.high.toNat

theorem Words.value_lt (a : Words) : a.value < B ^ 4 := by
  have l := a.low.isLt
  have ml := a.midLow.isLt
  have mh := a.midHigh.isLt
  have h := a.high.isLt
  simp only [Words.value, B, Nat.reducePow] at *
  omega

def addLimbs (a b : Words) : Words × Bool :=
  let low := addWord a.low b.low false
  let midLow := addWord a.midLow b.midLow low.2
  let midHigh := addWord a.midHigh b.midHigh midLow.2
  let high := addWord a.high b.high midHigh.2
  (⟨low.1, midLow.1, midHigh.1, high.1⟩, high.2)

theorem addLimbs_value (a b : Words) :
    (addLimbs a b).1.value + B ^ 4 * (addLimbs a b).2.toNat = a.value + b.value := by
  let low := addWord a.low b.low false
  let midLow := addWord a.midLow b.midLow low.2
  let midHigh := addWord a.midHigh b.midHigh midLow.2
  let high := addWord a.high b.high midHigh.2
  have h0 : low.1.toNat + B * low.2.toNat = a.low.toNat + b.low.toNat := addWord_value a.low b.low false
  have h1 : midLow.1.toNat + B * midLow.2.toNat = a.midLow.toNat + b.midLow.toNat + low.2.toNat :=
    addWord_value a.midLow b.midLow low.2
  have h2 : midHigh.1.toNat + B * midHigh.2.toNat = a.midHigh.toNat + b.midHigh.toNat + midLow.2.toNat :=
    addWord_value a.midHigh b.midHigh midLow.2
  have h3 : high.1.toNat + B * high.2.toNat = a.high.toNat + b.high.toNat + midHigh.2.toNat :=
    addWord_value a.high b.high midHigh.2
  change low.1.toNat + B * midLow.1.toNat + B ^ 2 * midHigh.1.toNat + B ^ 3 * high.1.toNat + B ^ 4 * high.2.toNat = _
  simp only [Words.value, B, Nat.reducePow] at h0 h1 h2 h3 ⊢
  omega

def mask38 (carry : Bool) : Word := if carry then 38 else 0

@[simp] theorem mask38_value (carry : Bool) : (mask38 carry).toNat = 38 * carry.toNat := by
  cases carry <;> decide

def packed (x : Words × Bool) : Nat :=
  x.1.value + wordBound * x.2.toNat

def addCarry38 (x : Words × Bool) : Words × Bool :=
  addLimbs x.1 ⟨mask38 x.2, 0, 0, 0⟩

theorem packed_sum (a b : Words) : packed (addLimbs a b) = a.value + b.value := by
  change (addLimbs a b).1.value + B ^ 4 * (addLimbs a b).2.toNat = _
  exact addLimbs_value a b

theorem packed_remainder (x : Words × Bool) : packed x % wordBound = x.1.value := by
  have bound : x.1.value < wordBound := x.1.value_lt
  exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt bound)

theorem packed_quotient (x : Words × Bool) : packed x / wordBound = x.2.toNat := by
  have bound : x.1.value < wordBound := x.1.value_lt
  have divisor : 0 < wordBound := by decide
  rw [packed, Nat.add_mul_div_left _ _ divisor, Nat.div_eq_of_lt bound, Nat.zero_add]

theorem packed_fold (x : Words × Bool) : packed (addCarry38 x) = foldCarry (packed x) := by
  rw [addCarry38, packed_sum, foldCarry, packed_remainder, packed_quotient]
  simp [Words.value]

def addLastCarry38 (x : Words × Bool) : Words :=
  { x.1 with low := x.1.low + mask38 x.2 }

theorem last_fold_value (x : Words × Bool) (bound : packed x < wordBound + 38) :
    (addLastCarry38 x).value = foldCarry (packed x) := by
  rw [foldCarry, packed_remainder, packed_quotient]
  cases x with
  | mk words carry =>
    change (addLastCarry38 (words, carry)).value = words.value + 38 * carry.toNat
    have noLowCarry : words.low.toNat + (mask38 carry).toNat < B := by
      cases carry
      · simpa [mask38, B] using words.low.isLt
      · have room : 76 ≤ B := by decide
        have lowLe : words.low.toNat ≤ words.value := by
          simp only [Words.value]
          omega
        simp only [packed, Bool.toNat_true, Nat.mul_one] at bound
        simp only [mask38_value, Bool.toNat_true, Nat.mul_one]
        omega
    change words.low.toNat + (mask38 carry).toNat < 2 ^ 64 at noLowCarry
    simp only [addLastCarry38, Words.value, BitVec.toNat_add]
    rw [Nat.mod_eq_of_lt noLowCarry, mask38_value]
    omega

theorem first_fold_bound (n : Nat) (bound : n < 2 * wordBound) :
    foldCarry n < wordBound + 38 := by
  have remainder := Nat.mod_lt n (by decide : 0 < wordBound)
  have quotient := (Nat.div_lt_iff_lt_mul (by decide : 0 < wordBound)).2 bound
  unfold foldCarry
  omega

theorem final_arithmetic (a b : Words) :
    let sum := addLimbs a b
    let first := addCarry38 sum
    let final := addLastCarry38 first
    final.value % modulus = (a.value + b.value) % modulus := by
  dsimp
  have ha : a.value < wordBound := a.value_lt
  have hb : b.value < wordBound := b.value_lt
  rw [last_fold_value, packed_fold, packed_sum, foldCarry_residue, foldCarry_residue]
  rw [packed_fold, packed_sum]
  exact first_fold_bound _ (by omega)

end Crypto.X25519.Add
