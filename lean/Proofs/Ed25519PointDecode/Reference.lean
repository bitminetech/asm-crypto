import Proofs.Ed25519PointDecode.Algebra
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Ed25519.PointDecode

open PointEncode (prime Encoding)
open PointDouble (F)

theorem reduce_lt (n : Nat) : reduce n < prime :=
  Nat.mod_lt n (by decide +kernel)

theorem cast_reduce (n : Nat) : (reduce n : F) = (n : F) :=
  ZMod.natCast_mod n prime

theorem cast_neg {u : Nat} (hu : u < prime) : (neg u : F) = -(u : F) := by
  rw [neg, cast_reduce, Nat.cast_sub (Nat.le_of_lt hu), ZMod.natCast_self, zero_sub]

theorem val_cast {u : Nat} (hu : u < prime) : (u : F).val = u := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu]

theorem cast_candidate (u v : Nat) :
    (candidate u v : F) = (u : F) * (v : F) ^ 3 *
      ((u : F) * (v : F) ^ 7) ^ exponent := by
  simp only [candidate, cast_reduce, Nat.powMod_def, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]

theorem unsignedRoot_sound {u v x : Nat} (hu : u < prime)
    (result : unsignedRoot u v = some x) :
    x < prime ∧ (v : F) * (x : F) ^ 2 = (u : F) := by
  dsimp only [unsignedRoot] at result
  split at result
  · rename_i h
    injection result with hx
    subst x
    refine ⟨reduce_lt _, ?_⟩
    simpa only [cast_reduce, Nat.cast_mul, Nat.cast_pow] using congrArg (fun n : Nat => (n : F)) h
  · split at result
    · rename_i h
      injection result with hx
      subst x
      have hh : (v : F) * (candidate u v : F) ^ 2 = -(u : F) := by
        have hh := congrArg (fun n : Nat => (n : F)) h
        change (reduce (v * candidate u v ^ 2) : F) = (neg u : F) at hh
        rwa [cast_reduce, Nat.cast_mul, Nat.cast_pow, cast_neg hu] at hh
      refine ⟨reduce_lt _, ?_⟩
      rw [cast_reduce, Nat.cast_mul, mul_pow, ← mul_assoc, hh, sqrtMinusOneSquare]
      simp only [mul_neg, mul_one, neg_neg]
    · cases result

theorem unsignedRoot_complete {u v : Nat} (hu : u < prime) (hv : (v : F) ≠ 0)
    {r : F} (hr : (v : F) * r ^ 2 = (u : F)) :
    ∃ x, unsignedRoot u v = some x := by
  have lift {n m : Nat} (hn : n < prime) (hm : m < prime)
      (eq : (n : F) = (m : F)) : n = m :=
    (val_cast hn).symm.trans ((congrArg ZMod.val eq).trans (val_cast hm))
  rcases candidate_square_for_root hr hv with h | h
  · have he : reduce (v * candidate u v ^ 2) = u := by
      apply lift (reduce_lt _) hu
      simpa only [cast_reduce, Nat.cast_mul, Nat.cast_pow, cast_candidate] using h
    exact ⟨candidate u v, by simp only [unsignedRoot, he, if_true]⟩
  · have he : reduce (v * candidate u v ^ 2) = neg u := by
      apply lift (reduce_lt _) (reduce_lt _)
      change (reduce (v * candidate u v ^ 2) : F) = (neg u : F)
      rw [cast_neg hu, cast_reduce, Nat.cast_mul, Nat.cast_pow, cast_candidate]
      exact h
    unfold unsignedRoot
    by_cases eq : neg u = u
    · exact ⟨candidate u v, by simp only [he, eq, if_true]⟩
    · exact ⟨reduce (candidate u v * sqrtMinusOne), by simp only [he, eq, if_false, if_true]⟩

theorem neg_eq_sub {x : Nat} (hx : x < prime) (hn : x ≠ 0) :
    neg x = prime - x := Nat.mod_eq_of_lt (by omega)

theorem selectSign_sound {bit x s : Nat} (hb : bit < 2) (hx : x < prime)
    (result : selectSign bit x = some s) :
    s < prime ∧ s % 2 = bit ∧ ((s : F) = (x : F) ∨ (s : F) = -(x : F)) := by
  have odd : prime % 2 = 1 := by decide +kernel
  unfold selectSign at result
  split at result
  · contradiction
  · rename_i nz
    split at result
    · rename_i hbit
      injection result with hs
      subst s
      exact ⟨hx, hbit, Or.inl rfl⟩
    · rename_i hbit
      injection result with hs
      subst s
      have hn : x ≠ 0 := by intro hz; simp [hz] at hbit nz; omega
      exact ⟨reduce_lt _, by rw [neg_eq_sub hx hn]; omega, Or.inr (cast_neg hx)⟩

theorem unsignedRoot_square {u v : Nat} (hu : u < prime) (hv : (v : F) ≠ 0)
    {x r : Nat} (root : unsignedRoot u v = some r) (hr : (v : F) * (x : F) ^ 2 = (u : F)) :
    (r : F) = (x : F) ∨ (r : F) = -(x : F) := by
  apply eq_or_eq_neg_of_sq_eq_sq
  exact mul_left_cancel₀ hv ((unsignedRoot_sound hu root).2.trans hr.symm)

theorem signBound (enc : Encoding) : sign enc < 2 := by
  have hb := EthLib.Base.ByteOrder.ofLE_lt enc
  unfold sign
  omega

theorem encode_coordinates (enc : Encoding) :
    PointEncode.encodeAffine (sign enc) (y enc) = enc := by
  unfold PointEncode.encodeAffine
  rw [Nat.mod_eq_of_lt (signBound enc)]
  unfold sign y
  rw [Nat.mul_comm (EthLib.Base.ByteOrder.ofLE enc / 2 ^ 255), Nat.mod_add_div]
  exact EthLib.Base.ByteOrder.toLE_ofLE enc

def CanonicalPoint (enc : Encoding) (x ordinate : Nat) : Prop :=
  ordinate = y enc ∧ ordinate < prime ∧ x < prime ∧
    x % 2 = sign enc ∧ PointDouble.OnCurve (x : F) (ordinate : F)

theorem curve_eq {x ordinate : Nat} :
    PointDouble.OnCurve (x : F) (ordinate : F) ↔
    (coefficient : F) * (ordinate : F) ^ 2 + 1 ≠ 0 ∧
      ((coefficient : F) * (ordinate : F) ^ 2 + 1) * (x : F) ^ 2 =
        (ordinate : F) ^ 2 - 1 := by
  change (ordinate : F) ^ 2 - (x : F) ^ 2 =
    1 + (coefficient : F) * (x : F) ^ 2 * (ordinate : F) ^ 2 ↔ _
  constructor
  · intro hc
    exact ⟨denominator_ne _, by linear_combination -hc⟩
  · rintro ⟨_, hc⟩
    linear_combination -hc

theorem cast_u (ordinate : Nat) : (reduce (ordinate ^ 2 + prime - 1) : F) =
    (ordinate : F) ^ 2 - 1 := by
  have h : 1 ≤ ordinate ^ 2 + prime := (show 1 ≤ prime by decide +kernel).trans (Nat.le_add_left _ _)
  rw [cast_reduce, Nat.cast_sub h,
    Nat.cast_add, Nat.cast_pow, ZMod.natCast_self, add_zero, Nat.cast_one]

theorem cast_v (ordinate : Nat) : (reduce (coefficient * ordinate ^ 2 + 1) : F) =
    (coefficient : F) * (ordinate : F) ^ 2 + 1 := by
  rw [cast_reduce, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]

theorem reference_sound {enc : Encoding} {x ordinate : Nat}
    (h : reference enc = some (x, ordinate)) : CanonicalPoint enc x ordinate := by
  dsimp only [reference] at h
  split at h
  · contradiction
  · rename_i hy
    have yy : y enc < prime := Nat.lt_of_not_ge hy
    cases hr : unsignedRoot (reduce (y enc ^ 2 + prime - 1))
        (reduce (coefficient * y enc ^ 2 + 1)) with
    | none => simp [hr] at h
    | some root =>
      rw [hr] at h
      change ((selectSign (sign enc) root).bind fun a => some (a, y enc)) = some (x, ordinate) at h
      cases hs : selectSign (sign enc) root with
      | none => simp [hs] at h
      | some sel =>
        rw [hs] at h
        change some (sel, y enc) = some (x, ordinate) at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨bound, rootEq⟩ := unsignedRoot_sound (reduce_lt _) hr
        obtain ⟨selBound, parity, hx⟩ := selectSign_sound (signBound enc) bound hs
        refine ⟨rfl, yy, selBound, parity, curve_eq.mpr ⟨denominator_ne _, ?_⟩⟩
        rw [cast_u, cast_v] at rootEq
        rcases hx with he | he
        · rwa [he]
        · rwa [he, neg_sq]

private theorem cast_injective_below {n m : Nat} (hn : n < prime) (hm : m < prime)
    (eq : (n : F) = (m : F)) : n = m :=
  (val_cast hn).symm.trans ((congrArg ZMod.val eq).trans (val_cast hm))

theorem selectSign_complete {bit x r : Nat} (hx : x < prime) (hr : r < prime)
    (parity : x % 2 = bit) (roots : (r : F) = (x : F) ∨ (r : F) = -(x : F)) :
    selectSign bit r = some x := by
  rcases roots with eq | eq
  · have er : r = x := cast_injective_below hr hx eq
    subst r
    have hn : ¬(x = 0 ∧ bit = 1) := by omega
    simp only [selectSign, hn, parity, if_false, if_true]
  · have er : r = neg x :=
      cast_injective_below hr (reduce_lt _) (eq.trans (cast_neg hx).symm)
    by_cases zx : x = 0
    · subst x
      have zr : r = 0 := er.trans (by decide +kernel)
      rw [zr, ← parity]
      rfl
    · have hrn : r = prime - x := er.trans (neg_eq_sub hx zx)
      have rn : r ≠ 0 := by omega
      have odd : prime % 2 = 1 := by decide +kernel
      have pr : r % 2 ≠ bit := by omega
      have hs : prime - r = x := by omega
      simp only [selectSign, rn, false_and, if_false, pr, neg_eq_sub hr rn, hs]

theorem reference_complete {enc : Encoding} {x ordinate : Nat}
    (valid : CanonicalPoint enc x ordinate) : reference enc = some (x, ordinate) := by
  obtain ⟨rfl, hy, hx, parity, curve⟩ := valid
  obtain ⟨vn, rootEq⟩ := curve_eq.mp curve
  have hneq : ¬y enc ≥ prime := by omega
  dsimp only [reference]
  rw [if_neg hneq]
  let u := reduce (y enc ^ 2 + prime - 1)
  let v := reduce (coefficient * y enc ^ 2 + 1)
  have hv : (v : F) ≠ 0 := by simpa only [v, cast_v] using vn
  have hroot : (v : F) * (x : F) ^ 2 = (u : F) := by
    simpa only [u, v, cast_v, cast_u] using rootEq
  obtain ⟨r, hr⟩ := unsignedRoot_complete (reduce_lt _) hv hroot
  change (do
    let root ← unsignedRoot u v
    let selected ← selectSign (sign enc) root
    pure (selected, y enc)) = some (x, y enc)
  rw [hr]
  change ((selectSign (sign enc) r).bind fun a => some (a, y enc)) = some (x, y enc)
  rw [selectSign_complete hx (unsignedRoot_sound (reduce_lt _) hr).1 parity
    (unsignedRoot_square (reduce_lt _) hv hr hroot)]
  rfl

theorem reference_exact (enc : Encoding) (x ordinate : Nat) :
    reference enc = some (x, ordinate) ↔ CanonicalPoint enc x ordinate :=
  ⟨reference_sound, reference_complete⟩

end Crypto.Ed25519.PointDecode
