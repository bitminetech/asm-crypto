import Proofs.KzgFrMul.MultiplyAccumulate

namespace Crypto.Kzg.FrMul

open Crypto.Poly1305 (Word addWord addWord_value)

/-- Add a correction product and discard the canceled least-significant limb. -/
def correctionLimbs (modulus current : List Word) (factor fifth sixth : Word) : List Word :=
  let main := multiplyLimbs modulus current factor 0#64
  let high := addWord fifth main.2 false
  let extra := addWord sixth 0#64 high.2
  (main.1 ++ [high.1, extra.1]).drop 1

theorem correctionLimbs_value (modulus current : List Word) (factor fifth sixth : Word)
    (size : modulus.length = current.length) (topBound : sixth.toNat < wordRadix - 1) :
    pack (correctionLimbs modulus current factor fifth sixth) =
      (pack (current ++ [fifth, sixth]) + pack modulus * factor.toNat) / wordRadix := by
  let main := multiplyLimbs modulus current factor 0#64
  let high := addWord fifth main.2 false
  let extra := addWord sixth 0#64 high.2
  have highValue := addWord_value fifth main.2 false
  have lowValue := multiplyLimbs_value modulus current factor 0#64 size
  have extraValue := addWord_value sixth 0#64 high.2
  have carryBound : high.2.toNat ≤ 1 := by cases high.2 <;> decide
  have noWrap : extra.2 = false := by
    cases wrapped : extra.2
    · rfl
    · change extra.1.toNat + wordRadix * extra.2.toNat = sixth.toNat + 0 + high.2.toNat at extraValue
      rw [wrapped, Bool.toNat_true, Nat.mul_one] at extraValue
      norm_num [wordRadix] at extraValue topBound
      omega
  change pack ((main.1 ++ [high.1, extra.1]).drop 1) = _
  rw [pack_drop_low, pack_append, pack_append]
  have length : main.1.length = modulus.length := multiplyLimbs_length modulus current factor 0#64 size
  rw [length, ← size]
  simp only [pack, Nat.mul_zero, Nat.add_zero]
  change pack main.1 + wordRadix ^ modulus.length * main.2.toNat =
    pack modulus * factor.toNat + pack current + 0 at lowValue
  change high.1.toNat + wordRadix * high.2.toNat = fifth.toNat + main.2.toNat + 0 at highValue
  change extra.1.toNat + wordRadix * extra.2.toNat = sixth.toNat + 0 + high.2.toNat at extraValue
  simp only [noWrap, Bool.toNat_false, Nat.mul_zero, Nat.add_zero, Nat.zero_add] at extraValue
  congr 1
  calc
    _ = pack main.1 + wordRadix ^ modulus.length * (fifth.toNat + main.2.toNat + wordRadix * sixth.toNat) := by
      rw [extraValue]
      calc
        _ = pack main.1 + wordRadix ^ modulus.length *
            ((high.1.toNat + wordRadix * high.2.toNat) + wordRadix * sixth.toNat) := by ring
        _ = _ := by
          rw [show high.1.toNat + wordRadix * high.2.toNat = fifth.toNat + main.2.toNat from highValue]
    _ = (pack main.1 + wordRadix ^ modulus.length * main.2.toNat) +
        wordRadix ^ modulus.length * (fifth.toNat + wordRadix * sixth.toNat) := by ring
    _ = _ := by rw [lowValue]; ring

end Crypto.Kzg.FrMul
