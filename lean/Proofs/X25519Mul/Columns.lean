import Reference.X25519Mul
import Proofs.X25519Add.FieldLayout
import Proofs.Poly1305.Words

namespace Crypto.X25519.Mul

open Crypto.X25519.Add (Word Words B wordBound)
open Crypto.Poly1305 (addWord addWord_value mulWords mulWords_value packWords)

structure Accumulator where
  low : Word
  middle : Word
  high : Word

def Accumulator.value (x : Accumulator) : Nat :=
  x.low.toNat + B * x.middle.toNat + B ^ 2 * x.high.toNat

def accumulate (x : Accumulator) (a b : Word) : Accumulator × Bool :=
  let product := mulWords a b
  let lo := addWord x.low product.1 false
  let mid := addWord x.middle product.2 lo.2
  let hi := addWord x.high 0#64 mid.2
  (⟨lo.1, mid.1, hi.1⟩, hi.2)

theorem accumulate_value (x : Accumulator) (a b : Word) :
    (accumulate x a b).1.value + B ^ 3 * (accumulate x a b).2.toNat = x.value + a.toNat * b.toNat := by
  let product := mulWords a b
  let lo := addWord x.low product.1 false
  let mid := addWord x.middle product.2 lo.2
  let hi := addWord x.high 0#64 mid.2
  have h0 := addWord_value x.low product.1 false
  have h1 := addWord_value x.middle product.2 lo.2
  have h2 := addWord_value x.high 0 mid.2
  have productEq := mulWords_value a b
  change lo.1.toNat + B * lo.2.toNat = x.low.toNat + product.1.toNat + 0 at h0
  change mid.1.toNat + B * mid.2.toNat = x.middle.toNat + product.2.toNat + lo.2.toNat at h1
  change hi.1.toNat + B * hi.2.toNat = x.high.toNat + 0 + mid.2.toNat at h2
  change product.1.toNat + B * product.2.toNat = a.toNat * b.toNat at productEq
  change (⟨lo.1, mid.1, hi.1⟩ : Accumulator).value + B ^ 3 * hi.2.toNat = _
  simp only [Accumulator.value, B, Nat.reducePow] at h0 h1 h2 productEq ⊢
  omega

theorem accumulate_no_wrap (x : Accumulator) (a b : Word)
    (fit : x.value + a.toNat * b.toNat < B ^ 3) :
    (accumulate x a b).1.value = x.value + a.toNat * b.toNat := by
  have h := accumulate_value x a b
  cases bit : (accumulate x a b).2
  · simpa [bit] using h
  · simp only [bit, Bool.toNat_true, Nat.mul_one] at h
    omega

def nextColumn (x : Accumulator) : Accumulator := ⟨x.middle, x.high, 0⟩

theorem split_column (x : Accumulator) :
    x.value = x.low.toNat + B * (nextColumn x).value := by
  simp only [Accumulator.value, nextColumn, B, Nat.reducePow,
    show (0 : Word).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero]
  omega

def weighted (x : List Nat) : Nat := x.foldr (fun limb rest => limb + B * rest) 0

def normalized (columns : List Nat) (carry : Nat) : List Word × Nat :=
  match columns with
  | [] => ([], carry)
  | limb :: rest =>
    let total := carry + limb
    let following := normalized rest (total / B)
    (BitVec.ofNat 64 total :: following.1, following.2)

theorem normalized_value (columns : List Nat) (carry : Nat) :
    weighted ((normalized columns carry).1.map BitVec.toNat) +
      B ^ columns.length * (normalized columns carry).2 = carry + weighted columns := by
  induction columns generalizing carry with
  | nil => simp [normalized, weighted]
  | cons limb rest ih =>
    let total := carry + limb
    let next := normalized rest (total / B)
    have part := ih (total / B)
    have split := Nat.mod_add_div total B
    change total % B + B * weighted (next.1.map BitVec.toNat) +
      B ^ (rest.length + 1) * next.2 = carry + (limb + B * weighted rest)
    have combine : total % B + B * weighted (next.1.map BitVec.toNat) +
        B ^ (rest.length + 1) * next.2 =
        total % B + B * (weighted (next.1.map BitVec.toNat) + B ^ rest.length * next.2) := by ring
    rw [combine, part]
    change total % B + B * (total / B + weighted rest) = _
    rw [Nat.mul_add, ← Nat.add_assoc, split]
    simp [total, Nat.add_assoc]

def loColumns (a b : Words) : List Nat :=
  [a.low.toNat * b.low.toNat,
   a.low.toNat * b.midLow.toNat + a.midLow.toNat * b.low.toNat,
   a.low.toNat * b.midHigh.toNat + a.midLow.toNat * b.midLow.toNat + a.midHigh.toNat * b.low.toNat,
   a.low.toNat * b.high.toNat + a.midLow.toNat * b.midHigh.toNat +
     a.midHigh.toNat * b.midLow.toNat + a.high.toNat * b.low.toNat,
   a.midLow.toNat * b.high.toNat + a.midHigh.toNat * b.midHigh.toNat + a.high.toNat * b.midLow.toNat,
   a.midHigh.toNat * b.high.toNat + a.high.toNat * b.midHigh.toNat]

def lastColumn (a b : Words) : Nat := a.high.toNat * b.high.toNat

theorem columns_value (a b : Words) :
    weighted (loColumns a b) + B ^ 6 * lastColumn a b = a.value * b.value := by
  simp [loColumns, lastColumn, weighted, Words.value, B]
  ring

def normalizedProduct (a b : Words) : List Word × Nat :=
  let head := normalized (loColumns a b) 0
  (head.1, head.2 + lastColumn a b)

theorem normalizedProduct_value (a b : Words) :
    weighted ((normalizedProduct a b).1.map BitVec.toNat) +
      B ^ 6 * (normalizedProduct a b).2 = a.value * b.value := by
  have step := normalized_value (loColumns a b) 0
  change weighted ((normalized (loColumns a b) 0).1.map BitVec.toNat) +
    B ^ 6 * (normalized (loColumns a b) 0).2 = 0 + weighted (loColumns a b) at step
  change weighted ((normalized (loColumns a b) 0).1.map BitVec.toNat) +
    B ^ 6 * ((normalized (loColumns a b) 0).2 + lastColumn a b) = a.value * b.value
  rw [Nat.mul_add, ← Nat.add_assoc, step, Nat.zero_add, columns_value]

theorem normalizedProduct_top (a b : Words) : (normalizedProduct a b).2 < B ^ 2 := by
  have bound : a.value * b.value < B ^ 4 * B ^ 4 :=
    Nat.mul_lt_mul_of_lt_of_lt a.value_lt b.value_lt
  have relation := normalizedProduct_value a b
  simp only [B, Nat.reducePow] at relation bound ⊢
  omega

end Crypto.X25519.Mul
