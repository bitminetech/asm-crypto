import Proofs.X25519Mul.Columns

namespace Crypto.X25519.Mul

open Crypto.X25519.Add (B Word Words wordBound)

def productWord (a b : Words) (i : Nat) : Word :=
  let wide := normalizedProduct a b
  if i = 6 then BitVec.ofNat 64 wide.2
  else if i = 7 then BitVec.ofNat 64 (wide.2 / B)
  else wide.1[i]?.getD 0

def lowProductWords (a b : Words) : Words :=
  ⟨productWord a b 0, productWord a b 1, productWord a b 2, productWord a b 3⟩

def highProductWords (a b : Words) : Words :=
  ⟨productWord a b 4, productWord a b 5, productWord a b 6, productWord a b 7⟩

theorem product_words_value (a b : Words) :
    (lowProductWords a b).value + wordBound * (highProductWords a b).value = a.value * b.value := by
  let parts := normalizedProduct a b
  have top := normalizedProduct_top a b
  have hh : parts.2 / B < B := by
    change parts.2 < B ^ 2 at top
    simp only [B, Nat.reducePow] at top ⊢
    omega
  have split := Nat.mod_add_div parts.2 B
  have value := normalizedProduct_value a b
  have words : parts.1 = [productWord a b 0, productWord a b 1, productWord a b 2,
      productWord a b 3, productWord a b 4, productWord a b 5] := by rfl
  have l : (productWord a b 6).toNat = parts.2 % B := by rfl
  have h : (productWord a b 7).toNat = parts.2 / B := by
    change (parts.2 / B) % B = _
    exact Nat.mod_eq_of_lt hh
  change weighted (parts.1.map BitVec.toNat) + B ^ 6 * parts.2 = _ at value
  rw [words] at value
  conv_lhs => unfold lowProductWords highProductWords Words.value
  simp only [weighted, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, l, h,
    B, wordBound, Nat.reducePow] at split value ⊢
  omega

end Crypto.X25519.Mul
