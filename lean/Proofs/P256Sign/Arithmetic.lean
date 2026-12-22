import Proofs.P256Sign.Schedule
import Proofs.P256PublicKey.GeneratorBridge
import Reference.P256ModPow
import Mathlib.Tactic.Ring

namespace Crypto.P256.Sign
open EthLib.Cryptography.Secp256r1 (Fp Fn Point)
open Crypto.P256.ModMul (radix referenceValue)

set_option maxRecDepth 24000
set_option maxHeartbeats 4500000

abbrev order := Fn.modulus
abbrev R2 := radix * radix % order

/-- The seven products and the sum and power calls in one round. -/
def scalarCalls (r d e k : Nat) : Nat :=
  let mul := referenceValue order
  let rr := mul r R2
  let dd := mul d R2
  let rd := mul rr dd
  let ee := mul e R2
  let sum := (rd + ee) % order
  let kk := mul k R2
  let inverse := Crypto.P256.ModPow.referenceValue order kk (order - 2)
  mul (mul inverse sum) 1

private theorem bounded (v : Int) (m : Nat) (pos : 0 < (m : Int)) :
    (v % m).toNat < m := by
  have hi := Int.emod_lt_of_pos v pos
  have lo := Int.emod_nonneg v (ne_of_gt pos)
  apply Int.ofNat_lt.mp
  rw [Int.toNat_of_nonneg lo]
  exact hi

theorem product_lt (a b : Nat) : referenceValue order a b < order := by
  unfold referenceValue
  apply bounded
  exact_mod_cast (show 0 < order by decide +kernel)

theorem cast_product (a b : Nat) :
    (referenceValue order a b : ZMod order) =
      (a : ZMod order) * b * (radix.gcdA order : ZMod order) := by
  have emod (u : Int) (m : Nat) (pos : (m : Int) ≠ 0) :
      ((u % (m : Int)).toNat : ZMod m) = (u : ZMod m) := by
    rw [← Int.cast_natCast (R := ZMod m) ((u % (m : Int)).toNat),
      Int.toNat_of_nonneg (Int.emod_nonneg u pos), ZMod.intCast_mod]
  unfold referenceValue
  rw [emod _ _ (by exact_mod_cast (show order ≠ 0 by decide +kernel))]
  simp only [Int.cast_mul,Int.cast_natCast]

theorem fermat (a : ZMod order) : a ^ (order - 2) = a⁻¹ := by
  by_cases h : a = 0
  · subst a
    rw [zero_pow (by decide : order - 2 ≠ 0), inv_zero]
  · apply mul_left_cancel₀ h
    rw [mul_inv_cancel₀ h, ← pow_succ']
    have e : order - 2 + 1 = Fintype.card (ZMod order) - 1 := by
      rw [ZMod.card]
      decide +kernel
    rw [e]
    exact FiniteField.pow_card_sub_one_eq_one a h

private theorem bezout (a m : Nat) (h : a.Coprime m) :
    (a : ZMod m) * (a.gcdA m : ZMod m) = 1 := by
  have e := Nat.gcd_eq_gcd_ab a m
  rw [show Nat.gcd a m = 1 from h] at e
  have q := congrArg (fun x : Int => (x : ZMod m)) e
  simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Nat.cast_one,Int.cast_one,
    ZMod.natCast_self,zero_mul,add_zero] using q.symm

theorem unit : (radix : ZMod order) * (radix.gcdA order : ZMod order) = 1 :=
  bezout _ _ (by change Nat.gcd radix order = 1; decide +kernel)

theorem lifted (x : Nat) :
    (referenceValue order x R2 : ZMod order) = (x : ZMod order) * radix := by
  rw [cast_product, R2, ZMod.natCast_mod, Nat.cast_mul, mul_assoc,
    mul_assoc (radix : ZMod order), unit, mul_one]

theorem scaled (x y : ZMod order) :
    x * radix * (y * radix) * (radix.gcdA order : ZMod order) = x * y * radix := by
  rw [mul_assoc, mul_assoc y, unit, mul_one, mul_right_comm]

attribute [local irreducible] referenceValue Fn.inv Point.mul

theorem scalarCalls_eq (r d e k : Fn) :
    scalarCalls r.val d.val e.val k.val = (k.inv * (e + r * d)).val := by
  have cast (x : Fn) : (x.val : ZMod order) = Fn.toZMod x :=
    ZMod.natCast_zmod_val (Fn.toZMod x)
  have eq : (scalarCalls r.val d.val e.val k.val : ZMod order) =
      Fn.toZMod (k.inv * (e + r * d)) := by
    unfold scalarCalls
    dsimp only
    rw [cast_product, Nat.cast_one, mul_one, cast_product, Crypto.P256.ModPow.referenceValue,
      Crypto.P256.ModPow.encodeMont, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow,
      Crypto.P256.ModPow.decodeMont, cast_product, lifted, Nat.cast_one, mul_one,
      mul_assoc (k.val : ZMod order), unit, mul_one, fermat,
      ZMod.natCast_mod, Nat.cast_add, cast_product, lifted, lifted, lifted, scaled,
      ← add_mul, scaled, mul_assoc, unit, mul_one, map_mul, map_add, map_mul, Fn.toZMod_inv,
      cast k, cast e, cast r, cast d, add_comm]
  have h := congrArg ZMod.val eq
  rw [ZMod.val_natCast_of_lt (show scalarCalls r.val d.val e.val k.val < order from product_lt _ _)] at h
  exact h

def generatorX (k : Fn) : Nat :=
  let q := PointMul.reference k.val PublicKey.generator
  (PointAffine.reference ⟨q.x,q.y,q.z⟩).1

theorem generatorX_eq (k : Fn) (positive : 0 < k.val) :
    generatorX k = (match Point.mul k Point.generator with
      | .infinity => 0
      | .affine x _ => x.val) := by
  let q := PointMul.reference k.val PublicKey.generator
  have eq : PublicKey.ethlibPointFromHomogeneous ⟨q.x,q.y,q.z⟩ = Point.mul k Point.generator :=
    PublicKey.local_generator_mul_eq k.val k.isLt
  have finite := PublicKey.finite_of_point_ne_infinity _ eq (by
    rw [← eq]
    exact PublicKey.local_generator_mul_ne_infinity k.val ⟨positive,k.isLt⟩)
  rw [← eq, PublicKey.ethlibPointFromHomogeneous]
  dsimp only
  rw [if_neg finite]
  rfl

def computed (d e : Fn) (t : Nat) : Option Pick :=
  let k := operand t
  let x := generatorX k
  let r := x % order
  let s := scalarCalls r d.val e.val k.val
  if 0 < t ∧ t < order then
    if r = 0 ∨ s = 0 then none else some (Fin.ofNat _ x, Fin.ofNat _ s)
  else none

theorem computed_eq (d e : Fn) (t : Nat) : computed d e t = candidate d e t := by
  have z (a : Fn) : a.val = 0 ↔ a = 0 :=
    ⟨fun h => Fin.ext h, fun h => by rw [h]; rfl⟩
  have canon {n : Nat} [NeZero n] (a : Fin n) : Fin.ofNat n a.val = a :=
    Fin.ext (Nat.mod_eq_of_lt a.isLt)
  have k := (operand_bounds t).1
  unfold computed candidate
  dsimp only
  rw [generatorX_eq _ k]
  cases pt : Point.mul (operand t) Point.generator with
  | infinity =>
    have bad : 0 % order = 0 := rfl
    have bad' : Fin.ofNat order (0 : Fp).val = 0 := rfl
    simp only [bad,bad',true_or,if_true,ite_self,order]
  | affine x y =>
    have modval : x.val % order = (Fin.ofNat Fn.modulus x.val).val := rfl
    dsimp only
    rw [modval,scalarCalls_eq]
    simp only [z,canon,order]

def execute (d e : Fn) : Nat → EthLib.Cryptography.Rfc6979.NonceState → Option Pick → Option Pick
  | 0, _, saved => saved
  | n+1, state, saved =>
    let (t,next) := EthLib.Cryptography.Rfc6979.nonceNext state
    execute d e n (EthLib.Cryptography.Rfc6979.nonceReject next) (saved.or (computed d e t))

theorem execute_eq (d e : Fn) (n : Nat) (st : EthLib.Cryptography.Rfc6979.NonceState)
    (saved : Option Pick) : execute d e n st saved = scan d e n st saved := by
  induction n generalizing st saved with
  | zero => rfl
  | succ n ih =>
    rw [execute,scan]
    dsimp only
    rw [computed_eq,ih]

end Crypto.P256.Sign
