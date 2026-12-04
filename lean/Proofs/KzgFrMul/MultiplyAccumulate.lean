import Proofs.KzgFrMul.LimbArithmetic

namespace Crypto.Kzg.FrMul

open Crypto.Poly1305 (Word addWord addWord_value mulWords mulWords_value packWords)

/-- One CIOS limb update, with the same two carries as the x86-64 multiply/add sequence. -/
def multiplyAccumulate (a b carry current : Word) : Word × Word :=
  let mulPair := mulWords a b
  let first := addWord mulPair.1 carry false
  let firstHigh := addWord mulPair.2 0 first.2
  let second := addWord first.1 current false
  let secondHigh := addWord firstHigh.1 0 second.2
  (second.1, secondHigh.1)

theorem multiplyAccumulate_value (a b carry current : Word) :
    let result := multiplyAccumulate a b carry current
    packWords result.1 result.2 = a.toNat * b.toNat + carry.toNat + current.toNat := by
  let mulPair := mulWords a b
  let first := addWord mulPair.1 carry false
  let firstHigh := addWord mulPair.2 0 first.2
  let second := addWord first.1 current false
  let secondHigh := addWord firstHigh.1 0 second.2
  have prod := mulWords_value a b
  have low₁ := addWord_value mulPair.1 carry false
  have high₁ := addWord_value mulPair.2 0 first.2
  have low₂ := addWord_value first.1 current false
  have high₂ := addWord_value firstHigh.1 0 second.2
  change mulPair.1.toNat + wordRadix * mulPair.2.toNat = a.toNat * b.toNat at prod
  change first.1.toNat + wordRadix * first.2.toNat = mulPair.1.toNat + carry.toNat + 0 at low₁
  change firstHigh.1.toNat + wordRadix * firstHigh.2.toNat = mulPair.2.toNat + 0 + first.2.toNat at high₁
  change second.1.toNat + wordRadix * second.2.toNat = first.1.toNat + current.toNat + 0 at low₂
  change secondHigh.1.toNat + wordRadix * secondHigh.2.toNat = firstHigh.1.toNat + 0 + second.2.toNat at high₂
  have maxA : a.toNat ≤ wordRadix - 1 := Nat.le_of_lt_succ a.isLt
  have maxB : b.toNat ≤ wordRadix - 1 := Nat.le_of_lt_succ b.isLt
  have maxCarry : carry.toNat < wordRadix := carry.isLt
  have maxCurrent : current.toNat < wordRadix := current.isLt
  have maxProd := Nat.mul_le_mul maxA maxB
  change second.1.toNat + wordRadix * secondHigh.1.toNat = a.toNat * b.toNat + carry.toNat + current.toNat
  norm_num [wordRadix] at prod low₁ high₁ low₂ high₂ maxProd maxCarry maxCurrent ⊢
  omega

/-- Add a product by one limb to an equally wide accumulator. -/
def multiplyLimbs (digits acc : List Word) (digit carry : Word) : List Word × Word :=
  match digits, acc with
  | a :: rest, x :: tail =>
    let head := multiplyAccumulate a digit carry x
    let after := multiplyLimbs rest tail digit head.2
    (head.1 :: after.1, after.2)
  | _, _ => ([], carry)

theorem multiplyLimbs_length (digits acc : List Word) (digit carry : Word)
    (size : digits.length = acc.length) : (multiplyLimbs digits acc digit carry).1.length = digits.length := by
  induction digits generalizing acc carry with
  | nil => rfl
  | cons a rest ih =>
    cases acc with
    | nil => simp at size
    | cons x tail =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at size
      simp only [multiplyLimbs, List.length_cons, ih _ _ size]

theorem multiplyLimbs_value (digits acc : List Word) (digit carry : Word)
    (size : digits.length = acc.length) :
    let out := multiplyLimbs digits acc digit carry
    pack out.1 + wordRadix ^ digits.length * out.2.toNat =
      pack digits * digit.toNat + pack acc + carry.toNat := by
  induction digits generalizing acc carry with
  | nil => cases acc <;> simp_all [multiplyLimbs, pack]
  | cons a rest ih =>
    cases acc with
    | nil => simp at size
    | cons x tail =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at size
      let head := multiplyAccumulate a digit carry x
      let next := multiplyLimbs rest tail digit head.2
      have h : head.1.toNat + wordRadix * head.2.toNat = a.toNat * digit.toNat + carry.toNat + x.toNat :=
        multiplyAccumulate_value a digit carry x
      have tailValue := ih tail head.2 size
      change head.1.toNat + wordRadix * pack next.1 + wordRadix ^ (rest.length + 1) * next.2.toNat =
        (a.toNat + wordRadix * pack rest) * digit.toNat + (x.toNat + wordRadix * pack tail) + carry.toNat
      calc
        _ = head.1.toNat + wordRadix * (pack next.1 + wordRadix ^ rest.length * next.2.toNat) := by
          rw [Nat.pow_succ]
          ring
        _ = head.1.toNat + wordRadix * (pack rest * digit.toNat + pack tail + head.2.toNat) := by
          rw [show pack next.1 + wordRadix ^ rest.length * next.2.toNat = _ from tailValue]
        _ = _ := by
          calc
            _ = (head.1.toNat + wordRadix * head.2.toNat) + wordRadix * (pack rest * digit.toNat + pack tail) := by ring
            _ = _ := by rw [h]; ring

end Crypto.Kzg.FrMul
