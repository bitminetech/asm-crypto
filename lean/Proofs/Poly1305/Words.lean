import Proofs.Poly1305.State
import Proofs.Poly1305.BlockStep

namespace Crypto.Poly1305

def packWords (lo hi : Word) : Nat := lo.toNat + radix * hi.toNat

def addWord (a b : Word) (carry : Bool) : Word × Bool :=
  let sum := a.toNat + b.toNat + carry.toNat
  (BitVec.ofNat 64 sum, decide (radix ≤ sum))

theorem addWord_value (a b : Word) (carry : Bool) :
    (addWord a b carry).1.toNat + radix * (addWord a b carry).2.toNat =
      a.toNat + b.toNat + carry.toNat := by
  let sum := a.toNat + b.toNat + carry.toNat
  have aFit := a.isLt
  have bFit := b.isLt
  have cFit : carry.toNat ≤ 1 := by cases carry <;> decide
  have bound : sum < 2 * radix := by
    change a.toNat < radix at aFit
    change b.toNat < radix at bFit
    unfold sum
    omega
  have n : (addWord a b carry).1.toNat = sum % radix := rfl
  have c : (addWord a b carry).2.toNat = sum / radix := by
    change (decide (radix ≤ sum)).toNat = _
    by_cases carries : radix ≤ sum
    · simp only [carries, decide_true]
      change 1 = _
      unfold radix at carries bound ⊢
      omega
    · simp only [carries, decide_false]
      change 0 = _
      exact (Nat.div_eq_of_lt (Nat.lt_of_not_ge carries)).symm
  rw [n, c]
  exact split_word sum

theorem addWord_result (a b : Word) (carry : Bool) :
    (addWord a b carry).1 = (a + b) + BitVec.ofNat 64 carry.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [addWord, BitVec.toNat_add, Nat.add_mod_mod, Nat.mod_add_mod]

theorem addWord_add (a b : Word) : (addWord a b false).1 = a + b := by
  simp [addWord_result]

theorem addWord_carry (a b : Word) : (addWord a b false).2 = decide ((a + b).toNat < a.toNat) := by
  have sum := addWord_value a b false
  rw [addWord_add] at sum
  have aFit : a.toNat < radix := a.isLt
  have bFit : b.toNat < radix := b.isLt
  cases cf : (addWord a b false).2 with
  | false =>
    have noWrap : a.toNat ≤ (a + b).toNat := by
      rw [cf] at sum
      change (a + b).toNat = a.toNat + b.toNat at sum
      omega
    simp only [Nat.not_lt.mpr noWrap, decide_false]
  | true =>
    have wraps : (a + b).toNat < a.toNat := by
      rw [cf] at sum
      change (a + b).toNat + radix = a.toNat + b.toNat at sum
      omega
    simp only [wraps, decide_true]

def mulWords (a b : Word) : Word × Word :=
  let product := a.toNat * b.toNat
  (BitVec.ofNat 64 product, BitVec.ofNat 64 (product / radix))

theorem mulWords_value (a b : Word) :
    packWords (mulWords a b).1 (mulWords a b).2 = a.toNat * b.toNat := by
  let p := a.toNat * b.toNat
  have productBound : p < radix ^ 2 := by
    have aFit : a.toNat < radix := a.isLt
    have bFit : b.toNat < radix := b.isLt
    unfold p
    rw [pow_two]
    exact Nat.mul_lt_mul_of_lt_of_lt aFit bFit
  have high : p / radix < radix := by
    apply (Nat.div_lt_iff_lt_mul radix_positive).mpr
    rwa [← pow_two]
  change (p % radix) + radix * (p / radix % radix) = _
  rw [Nat.mod_eq_of_lt high]
  exact split_word p

def addPair (a b : Word × Word) : Word × Word :=
  let lo := addWord a.1 b.1 false
  (lo.1, (addWord a.2 b.2 lo.2).1)

theorem addPair_value (a b : Word × Word)
    (fits : packWords a.1 a.2 + packWords b.1 b.2 < radix ^ 2) :
    packWords (addPair a b).1 (addPair a b).2 = packWords a.1 a.2 + packWords b.1 b.2 := by
  let lo := addWord a.1 b.1 false
  let hi := addWord a.2 b.2 lo.2
  have first := addWord_value a.1 b.1 false
  change lo.1.toNat + radix * lo.2.toNat = a.1.toNat + b.1.toNat + 0 at first
  have second := addWord_value a.2 b.2 lo.2
  change hi.1.toNat + radix * hi.2.toNat = _ at second
  have pair :
      packWords a.1 a.2 + packWords b.1 b.2 =
        packWords lo.1 hi.1 + radix ^ 2 * hi.2.toNat := by
    unfold packWords at *
    calc
      _ = a.1.toNat + b.1.toNat + radix * (a.2.toNat + b.2.toNat) := by ring
      _ = lo.1.toNat + radix * (a.2.toNat + b.2.toNat + lo.2.toNat) := by
        have same := congrArg (· + radix * (a.2.toNat + b.2.toNat)) first
        try dsimp only at same
        simp only [Nat.add_zero] at same
        rw [← same]
        ring
      _ = _ := by rw [← second]; ring
  have noWrap : hi.2.toNat = 0 := by
    by_contra! extra
    have carry := Nat.mul_le_mul_left (radix ^ 2) (show 1 ≤ hi.2.toNat by omega)
    rw [Nat.mul_one] at carry
    omega
  change packWords lo.1 hi.1 = _
  simpa only [noWrap, Nat.mul_zero, Nat.add_zero] using pair.symm

end Crypto.Poly1305
