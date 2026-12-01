import Proofs.Poly1305.Words

namespace Crypto.Poly1305

def emitLimbs (h0 h1 h2 s0 s1 : Word) : Word × Word :=
  let low := addWord h0 5#64 false
  let high := addWord h1 0#64 low.2
  let top := h2 + BitVec.ofNat 64 high.2.toNat
  let reduced := if 4 ≤ top.toNat then (low.1, high.1) else (h0, h1)
  addPair reduced (s0, s1)

theorem packWords_lt (a b : Word) : packWords a b < radix ^ 2 := by
  have lo : a.toNat < radix := a.isLt
  have hi : b.toNat < radix := b.isLt
  unfold packWords radix at *
  omega

theorem addPair_mod (a b : Word × Word) :
    packWords (addPair a b).1 (addPair a b).2 =
      (packWords a.1 a.2 + packWords b.1 b.2) % radix ^ 2 := by
  let low := addWord a.1 b.1 false
  let high := addWord a.2 b.2 low.2
  have l := addWord_value a.1 b.1 false
  have h := addWord_value a.2 b.2 low.2
  change low.1.toNat + radix * low.2.toNat = a.1.toNat + b.1.toNat + 0 at l
  change high.1.toNat + radix * high.2.toNat = a.2.toNat + b.2.toNat + low.2.toNat at h
  have sum : packWords a.1 a.2 + packWords b.1 b.2 =
      packWords low.1 high.1 + radix ^ 2 * high.2.toNat := by
    unfold packWords
    calc
      _ = (a.1.toNat + b.1.toNat + 0) + radix * (a.2.toNat + b.2.toNat) := by ring
      _ = low.1.toNat + radix * (a.2.toNat + b.2.toNat + low.2.toNat) := by rw [← l]; ring
      _ = _ := by rw [← h]; ring
  change packWords low.1 high.1 = _
  rw [sum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (packWords_lt _ _)]

theorem emitLimbs_reference (h0 h1 h2 s0 s1 : Word) (bound : accValue h0 h1 h2 < 2 * modulus) :
    packWords (emitLimbs h0 h1 h2 s0 s1).1 (emitLimbs h0 h1 h2 s0 s1).2 =
      (accValue h0 h1 h2 % modulus + packWords s0 s1) % radix ^ 2 := by
  let lo := addWord h0 5#64 false
  let hi := addWord h1 0#64 lo.2
  let top := h2 + BitVec.ofNat 64 hi.2.toNat
  let h := accValue h0 h1 h2
  have first := addWord_value h0 5#64 false
  have second := addWord_value h1 0#64 lo.2
  change lo.1.toNat + radix * lo.2.toNat = h0.toNat + 5 + 0 at first
  change hi.1.toNat + radix * hi.2.toNat = h1.toNat + 0 + lo.2.toNat at second
  have h2Fit : h2.toNat < 8 := by
    rw [modulus_eq] at bound
    unfold accValue limbs radix at bound
    omega
  have carryFit : hi.2.toNat ≤ 1 := by cases hi.2 <;> decide
  have topValue : top.toNat = h2.toNat + hi.2.toNat := by
    unfold top
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : hi.2.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : h2.toNat + hi.2.toNat < 2 ^ 64)]
  have sum : h + 5 = packWords lo.1 hi.1 + radix ^ 2 * top.toNat := by
    rw [topValue]
    unfold h accValue limbs packWords
    calc
      _ = (h0.toNat + 5 + 0) + radix * (h1.toNat + 0) + radix ^ 2 * h2.toNat := by ring
      _ = lo.1.toNat + radix * (h1.toNat + 0 + lo.2.toNat) + radix ^ 2 * h2.toNat := by
        rw [← first]
        ring
      _ = _ := by rw [← second]; ring
  have initial := packWords_lt h0 h1
  have adjusted := packWords_lt lo.1 hi.1
  have limit : 4 ≤ top.toNat ↔ modulus ≤ h := by
    rw [modulus_eq]
    unfold radix at sum adjusted ⊢
    omega
  change packWords (addPair (if 4 ≤ top.toNat then (lo.1, hi.1) else (h0, h1)) (s0, s1)).1
    (addPair (if 4 ≤ top.toNat then (lo.1, hi.1) else (h0, h1)) (s0, s1)).2 = _
  rw [addPair_mod]
  change _ = (h % modulus + _) % _
  by_cases reduce : 4 ≤ top.toNat
  · simp only [if_pos reduce]
    have lower := limit.mp reduce
    have adjustedEq : (h - modulus) % radix ^ 2 = packWords lo.1 hi.1 := by
      have eq : h - modulus = packWords lo.1 hi.1 + radix ^ 2 * (top.toNat - 4) := by
        rw [modulus_eq]
        unfold radix at sum reduce ⊢
        omega
      rw [eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt adjusted]
    have residue : h % modulus = h - modulus := by
      rw [Nat.mod_eq_sub_mod lower, Nat.mod_eq_of_lt (by omega : h - modulus < modulus)]
    rw [residue, Nat.add_mod (h - modulus), adjustedEq, Nat.mod_eq_of_lt (packWords_lt s0 s1)]
  · simp only [if_neg reduce, Nat.mod_eq_of_lt (lt_of_not_ge (fun hp => reduce (limit.mpr hp)))]
    have original : h % radix ^ 2 = packWords h0 h1 := by
      change (packWords h0 h1 + radix ^ 2 * h2.toNat) % radix ^ 2 = _
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt initial]
    rw [Nat.add_mod h, original, Nat.mod_eq_of_lt (packWords_lt s0 s1)]

end Crypto.Poly1305
