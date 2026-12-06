import Reference.Ed25519PublicKey
import Reference.X25519Mul
import Reference.Curve25519Sub

namespace Crypto.Ed25519.PublicKey

open Crypto.X25519.Add (FieldElement RepresentsSum sumReference modulus)
open Crypto.X25519.Mul (RepresentsProduct productReference)
open Crypto.Reference.Curve25519Sub (RepresentsDifference differenceReference)
open EthLib.Base.ByteOrder (ofLE)

def residue (x : FieldElement) : Nat := reduce (ofLE x)

structure PointWords where
  x : FieldElement
  y : FieldElement
  z : FieldElement
  t : FieldElement

def PointWords.point (p : PointWords) : ExtendedPoint :=
  ⟨residue p.x, residue p.y, residue p.z, residue p.t⟩

private theorem sum_value {a b out : FieldElement} (h : RepresentsSum a b out) :
    residue out = plus (residue a) (residue b) := by
  exact h.trans (Nat.add_mod _ _ _)

private theorem product_value {a b out : FieldElement} (h : RepresentsProduct a b out) :
    residue out = times (residue a) (residue b) := by
  exact h.trans (Nat.mul_mod _ _ _)

private theorem difference_value {a b out : FieldElement} (h : RepresentsDifference a b out) :
    residue out = minus (residue a) (residue b) := by
  let p := modulus
  let r := ofLE b % p
  have fit : r ≤ p := Nat.le_of_lt (Nat.mod_lt _ (by decide))
  change residue out = ((ofLE a % p) % p + p - ((ofLE b % p) % p)) % p
  rw [Nat.mod_mod, Nat.mod_mod, Nat.add_sub_assoc fit]
  have formula : residue out = (ofLE a + (p - r)) % p := by
    change residue out = (ofLE a + (p - ofLE b % p)) % p
    rw [← Nat.add_sub_assoc fit]
    exact h
  exact formula.trans (Nat.mod_add_mod _ _ _).symm

private theorem mul_times_assoc (x y z : Nat) :
    times (times x y) z = times (times x z) y := by
  simp only [times, reduce, Nat.mod_mul_mod]
  rw [Nat.mul_right_comm]

private theorem add_times_double (x y : Nat) :
    plus (times x y) (times x y) = times (plus x x) y := by
  simp only [times, plus, reduce, Nat.mod_add_mod, Nat.add_mod_mod, Nat.mod_mul_mod,
    Nat.add_mul]

/-- Intermediate representatives in the linked addition call sequence. -/
structure AdditionCalls (p q out : PointWords) where
  pMinus : FieldElement
  qMinus : FieldElement
  a : FieldElement
  pPlus : FieldElement
  qPlus : FieldElement
  b : FieldElement
  tt : FieldElement
  c : FieldElement
  zz : FieldElement
  d : FieldElement
  e : FieldElement
  f : FieldElement
  g : FieldElement
  h : FieldElement
  subP : RepresentsDifference p.y p.x pMinus
  subQ : RepresentsDifference q.y q.x qMinus
  mulA : RepresentsProduct pMinus qMinus a
  addP : RepresentsSum p.y p.x pPlus
  addQ : RepresentsSum q.y q.x qPlus
  mulB : RepresentsProduct pPlus qPlus b
  mulTT : RepresentsProduct p.t q.t tt
  mulC : RepresentsProduct tt (EthLib.Base.ByteOrder.toLE 32 (plus coefficient coefficient)) c
  mulZZ : RepresentsProduct p.z q.z zz
  addD : RepresentsSum zz zz d
  subE : RepresentsDifference b a e
  subF : RepresentsDifference d c f
  addG : RepresentsSum d c g
  addH : RepresentsSum b a h
  mulX : RepresentsProduct e f out.x
  mulY : RepresentsProduct g h out.y
  mulT : RepresentsProduct e h out.t
  mulZ : RepresentsProduct f g out.z

theorem AdditionCalls.result {p q out : PointWords} (calls : AdditionCalls p q out) :
    out.point = add p.point q.point := by
  have coeffBound : plus coefficient coefficient < modulus := Nat.mod_lt _ (by decide)
  have coeff : residue (EthLib.Base.ByteOrder.toLE 32 (plus coefficient coefficient)) =
      plus coefficient coefficient := by
    have packedBound : plus coefficient coefficient < 256 ^ 32 :=
      coeffBound.trans (by decide +kernel : modulus < 256 ^ 32)
    have packed : ofLE (EthLib.Base.ByteOrder.toLE 32 (plus coefficient coefficient)) =
        plus coefficient coefficient := by
      rw [EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt packedBound]
    exact (congrArg (· % modulus) packed).trans (Nat.mod_eq_of_lt coeffBound)
  unfold PointWords.point add
  simp only [product_value calls.mulX, product_value calls.mulY, product_value calls.mulZ,
    product_value calls.mulT, difference_value calls.subE, difference_value calls.subF,
    sum_value calls.addG, sum_value calls.addH, product_value calls.mulA, product_value calls.mulB,
    product_value calls.mulC, sum_value calls.addD, product_value calls.mulTT, product_value calls.mulZZ,
    difference_value calls.subP, difference_value calls.subQ, sum_value calls.addP, sum_value calls.addQ,
    coeff, add_times_double]
  rw [mul_times_assoc (residue p.t) (residue q.t) (plus coefficient coefficient)]

/-- Intermediate representatives in the linked doubling call sequence. -/
structure DoublingCalls (p out : PointWords) where
  a : FieldElement
  b : FieldElement
  zz : FieldElement
  c : FieldElement
  h : FieldElement
  xy : FieldElement
  xy2 : FieldElement
  e : FieldElement
  g : FieldElement
  f : FieldElement
  mulA : RepresentsProduct p.x p.x a
  mulB : RepresentsProduct p.y p.y b
  mulZZ : RepresentsProduct p.z p.z zz
  addC : RepresentsSum zz zz c
  addH : RepresentsSum a b h
  addXY : RepresentsSum p.x p.y xy
  squareXY : RepresentsProduct xy xy xy2
  subE : RepresentsDifference h xy2 e
  subG : RepresentsDifference a b g
  addF : RepresentsSum c g f
  mulX : RepresentsProduct e f out.x
  mulY : RepresentsProduct g h out.y
  mulT : RepresentsProduct e h out.t
  mulZ : RepresentsProduct f g out.z

theorem DoublingCalls.result {p out : PointWords} (calls : DoublingCalls p out) :
    out.point = double p.point := by
  unfold PointWords.point double
  simp only [product_value calls.mulX, product_value calls.mulY, product_value calls.mulT,
    product_value calls.mulZ, difference_value calls.subE, difference_value calls.subG,
    sum_value calls.addF, sum_value calls.addH, sum_value calls.addC, product_value calls.squareXY,
    product_value calls.mulA, product_value calls.mulB, product_value calls.mulZZ, sum_value calls.addXY, square]

end Crypto.Ed25519.PublicKey
