import Proofs.BlsFpMul.X86ADXSteps
import Proofs.Poly1305.Words

namespace Crypto.BlsFpMul.X86_64.ADX

open Crypto.Poly1305 (Word addWord addWord_value mulWords mulWords_value)

/-- One interleaved ADX column preserves its two independent carry chains. -/
theorem column_value (a b lo hi : Word) (cf oflag : Bool) :
    let p := mulWords a b
    let l := addWord lo p.1 cf
    let h := addWord hi p.2 oflag
    l.1.toNat + Crypto.Poly1305.radix * h.1.toNat + Crypto.Poly1305.radix * l.2.toNat + Crypto.Poly1305.radix ^ 2 * h.2.toNat =
      lo.toNat + Crypto.Poly1305.radix * hi.toNat + a.toNat * b.toNat + cf.toNat + Crypto.Poly1305.radix * oflag.toNat := by
  have product := mulWords_value a b
  unfold Crypto.Poly1305.packWords at product
  have low := addWord_value lo (mulWords a b).1 cf
  have high := addWord_value hi (mulWords a b).2 oflag
  norm_num [Crypto.Poly1305.radix, Nat.pow_succ] at product low high ⊢
  omega

end Crypto.BlsFpMul.X86_64.ADX

namespace Crypto.BlsFpMul.X86_64.ADX

open Crypto.Poly1305 (Word addWord mulWords)
open Crypto.Kzg.FrMul (pack wordRadix)

def sweep (digit : Word) : List Word → List Word → Bool → Bool → List Word × Bool × Bool
  | x :: xs, lo :: hi :: rest, cf, oflag =>
    let p := mulWords digit x
    let l := addWord lo p.1 cf
    let h := addWord hi p.2 oflag
    let next := sweep digit xs (h.1 :: rest) l.2 h.2
    (l.1 :: next.1, next.2.1, next.2.2)
  | _, acc, cf, oflag => (acc, cf, oflag)

theorem sweep_value (digit : Word) (xs acc : List Word) (cf oflag : Bool)
    (room : xs.length + 1 ≤ acc.length) :
    let result := sweep digit xs acc cf oflag
    pack result.1 + wordRadix ^ xs.length * result.2.1.toNat +
      wordRadix ^ (xs.length + 1) * result.2.2.toNat =
      pack acc + digit.toNat * pack xs + cf.toNat + wordRadix * oflag.toNat := by
  induction xs generalizing acc cf oflag with
  | nil => simp [sweep, pack]
  | cons x xs ih =>
    cases acc with
    | nil => simp at room
    | cons lo acc =>
      cases acc with
      | nil => simp at room
      | cons hi rest =>
        let p := mulWords digit x
        let l := addWord lo p.1 cf
        let h := addWord hi p.2 oflag
        have next := ih (h.1 :: rest) l.2 h.2 (by simp at room ⊢; omega)
        have first := column_value digit x lo hi cf oflag
        simp only [sweep, List.length_cons, pack] at next ⊢
        simp only [List.length_cons, pack] at first
        simp only [Nat.pow_succ, Crypto.Poly1305.radix] at first next ⊢
        norm_num [wordRadix] at first next ⊢
        nlinarith

end Crypto.BlsFpMul.X86_64.ADX
