import Proofs.KzgFrMul.Montgomery
import Proofs.Poly1305.Words

namespace Crypto.Kzg.FrMul

open Crypto.Poly1305 (addWord addWord_value mulWords mulWords_value packWords)
open Crypto.Poly1305 (Word)

def pack : List Word → Nat
  | [] => 0
  | word :: tail => word.toNat + wordRadix * pack tail

def addWords : List Word → List Word → Bool → List Word × Bool
  | x :: xs, y :: ys, carry =>
      let head := addWord x y carry
      let tail := addWords xs ys head.2
      (head.1 :: tail.1, tail.2)
  | _, _, carry => ([], carry)

private theorem radix_agrees : Crypto.Poly1305.radix = wordRadix := rfl

theorem addWords_length (xs ys : List Word) (carry : Bool) (sizes : xs.length = ys.length) :
    (addWords xs ys carry).1.length = xs.length := by
  induction xs generalizing ys carry with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at sizes
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at sizes
      simp only [addWords, List.length_cons, ih _ _ sizes]

theorem addWords_value (xs ys : List Word) (carry : Bool) (sizes : xs.length = ys.length) :
    let result := addWords xs ys carry
    pack result.1 + wordRadix ^ xs.length * result.2.toNat = pack xs + pack ys + carry.toNat := by
  induction xs generalizing ys carry with
  | nil =>
    cases ys with
    | nil => simp [addWords, pack]
    | cons y ys => simp at sizes
  | cons x xs ih =>
    cases ys with
    | nil => simp at sizes
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at sizes
      let head := addWord x y carry
      let tail := addWords xs ys head.2
      have first := addWord_value x y carry
      rw [radix_agrees] at first
      have rest := ih ys head.2 sizes
      change head.1.toNat + wordRadix * pack tail.1 + wordRadix ^ (xs.length + 1) * tail.2.toNat =
        (x.toNat + wordRadix * pack xs) + (y.toNat + wordRadix * pack ys) + carry.toNat
      calc
        _ = head.1.toNat + wordRadix * (pack tail.1 + wordRadix ^ xs.length * tail.2.toNat) := by
          rw [Nat.pow_succ]; ring
        _ = (head.1.toNat + wordRadix * head.2.toNat) + wordRadix * (pack xs + pack ys) := by
          rw [rest]; ring
        _ = _ := by rw [first]; ring

theorem pack_append (xs ys : List Word) :
    pack (xs ++ ys) = pack xs + wordRadix ^ xs.length * pack ys := by
  induction xs with
  | nil => simp [pack]
  | cons head tail ih =>
    simp only [List.cons_append, List.length_cons, pack, ih, Nat.pow_succ]
    ring

theorem pack_eq_encoded (xs : List Word) : pack xs = encoded (xs.map BitVec.toNat) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [pack, List.map_cons, encoded, ih]

theorem pack_lt (xs : List Word) : pack xs < wordRadix ^ xs.length := by
  rw [pack_eq_encoded]
  have valid (d : Nat) (member : d ∈ xs.map BitVec.toNat) : d < wordRadix := by
    obtain ⟨word, _, rfl⟩ := List.mem_map.mp member
    exact word.isLt
  simpa only [List.length_map] using encoded_lt _ valid

theorem pack_drop_low (xs : List Word) : pack (xs.drop 1) = pack xs / wordRadix := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    change pack xs = (x.toNat + wordRadix * pack xs) / wordRadix
    rw [Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt x.isLt, Nat.zero_add]

theorem addWords_no_wrap (xs ys : List Word) (carry : Bool) (sizes : xs.length = ys.length)
    (fit : pack xs + pack ys + carry.toNat < wordRadix ^ xs.length) :
    pack (addWords xs ys carry).1 = pack xs + pack ys + carry.toNat := by
  have h := addWords_value xs ys carry sizes
  by_cases wraps : (addWords xs ys carry).2 = true
  · simp only [wraps, Bool.toNat_true, Nat.mul_one] at h
    omega
  · have clear : (addWords xs ys carry).2 = false := Bool.eq_false_iff.mpr wraps
    simpa only [clear, Bool.toNat_false, Nat.mul_zero, Nat.add_zero] using h

def lowProducts (xs : List Word) (word : Word) : List Word :=
  xs.map fun x => (mulWords x word).1

def highProducts (xs : List Word) (word : Word) : List Word :=
  xs.map fun x => (mulWords x word).2

/-- A product by one limb is the sum of the packed low halves and the shifted packed high halves. -/
theorem product_value (xs : List Word) (word : Word) :
    pack (lowProducts xs word) + wordRadix * pack (highProducts xs word) = pack xs * word.toNat := by
  induction xs with
  | nil => simp [lowProducts, highProducts, pack]
  | cons x xs ih =>
    let product := mulWords x word
    have first := mulWords_value x word
    unfold packWords at first
    rw [radix_agrees] at first
    change (product.1.toNat + wordRadix * pack (lowProducts xs word)) +
      wordRadix * (product.2.toNat + wordRadix * pack (highProducts xs word)) =
      (x.toNat + wordRadix * pack xs) * word.toNat
    calc
      _ = (product.1.toNat + wordRadix * product.2.toNat) +
          wordRadix * (pack (lowProducts xs word) + wordRadix * pack (highProducts xs word)) := by ring
      _ = _ := by rw [first, ih]; ring

end Crypto.Kzg.FrMul
