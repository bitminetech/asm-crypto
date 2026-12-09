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
