import Proofs.BlsSimpleSwu.Field
import Proofs.BlsG2Double.Plan

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
namespace Crypto.BlsSimpleSwu

open Crypto.BlsFp6Mul (Pair toFp2 fromFp2 toFp fromFp reduced add product fp2_add fp2_mul)
open Crypto.BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Bls (Fp Fp2)
open EthLib.Cryptography.Bls.HashToCurve (Z Aprime Bprime simpleSwu)

open Crypto.BlsSwuG (referenceValue curveValue)

def scaled (u : Pair) := product (fromFp2 Z) (product u u)
def denominator (z : Pair) := add (product z z) z
def zeroTest (d : Pair) := d.1 == 0 && d.2 == 0

/-- The exceptional branch multiplies B' by the inverse just stored in SW_S. -/
def exceptional := product (fromFp2 Bprime) (invert (product (fromFp2 Z) (fromFp2 Aprime)))

def increment (x : Pair) : Pair :=
  ((x.1 + fromFp Fp.one) % modulus, x.2)

def regular (d : Pair) :=
  product (product (negate (fromFp2 Bprime)) (invert (fromFp2 Aprime))) (increment (invert d))

def firstX (d : Pair) := if zeroTest d then exceptional else regular d

def selectY (u y : Pair) := if sign u = sign y then y else negate y

def selectPoint (u x : Pair) (root : Option Pair) : Option Point :=
  root.map fun y => (x, selectY u y)

def chooseRoots (u z x : Pair) (r₁ r₂ : Option Pair) : Option Point :=
  match r₁ with
  | some y => some (x, selectY u y)
  | none => selectPoint u (product z x) r₂

def choose (u z x : Pair) : Option Point :=
  chooseRoots u z x (squareRoot (referenceValue x)) (squareRoot (referenceValue (product z x)))

def plan (u : Pair) : Option Point :=
  let z := scaled u
  choose u z (firstX (denominator z))

variable {F : Type} [EthLib.Cryptography.BaseField F]

def candidate (d : Fp2 F) : Fp2 F :=
  if d.isZero then Bprime / (Z * Aprime) else
    (-Bprime / Aprime) * (EthLib.Cryptography.Fp2.one + d.inverse)

def oriented (u y : Fp2 F) := if u.sgn0 = y.sgn0 then y else -y

theorem increment_value (x : Fp2) :
    increment (fromFp2 x) = fromFp2 (EthLib.Cryptography.Fp2.one + x) := by
  rw [fp2_add]
  change ((fromFp x.c0 + fromFp Fp.one) % modulus,fromFp x.c1) =
    ((fromFp Fp.one + fromFp x.c0) % modulus,(0 + fromFp x.c1) % modulus)
  rw [Nat.add_comm (fromFp x.c0), Nat.zero_add, Nat.mod_eq_of_lt (show fromFp x.c1 < modulus from x.c1.lt)]

theorem scaled_value (u : Fp2) : scaled (fromFp2 u) = fromFp2 (Z * (u * u)) := by
  rw [scaled, ← fp2_mul, ← fp2_mul]

theorem denominator_value (z : Fp2) : denominator (fromFp2 z) = fromFp2 (z*z + z) := by
  rw [denominator, ← fp2_mul, ← fp2_add]

theorem zero_value (d : Fp2) : zeroTest (fromFp2 d) = d.isZero :=
  (Crypto.BlsG2Double.zero_predicate d).symm

theorem exceptional_value : exceptional = fromFp2 (Bprime / (Z * Aprime)) := by
  rw [exceptional, ← fp2_mul, invert_value, ← fp2_mul]
  rfl

theorem regular_value (d : Fp2) :
    regular (fromFp2 d) = fromFp2 ((-Bprime / Aprime) * (EthLib.Cryptography.Fp2.one + d.inverse)) := by
  rw [regular, neg_value, invert_value, invert_value, increment_value, ← fp2_mul, ← fp2_mul]
  rfl

theorem first_value (d : Fp2) : firstX (fromFp2 d) = fromFp2 (candidate d) := by
  rw [firstX, candidate, zero_value]
  split
  · exact exceptional_value
  · exact regular_value d

theorem select_value (u y : Fp2) :
    selectY (fromFp2 u) (fromFp2 y) = fromFp2 (oriented u y) := by
  have same (a b : Bool) : BitVec.ofNat 64 a.toNat = BitVec.ofNat 64 b.toNat ↔ a = b := by
    cases a <;> cases b <;> decide +kernel
  simp only [selectY, sign_value, same, neg_value, oriented]
  split <;> rfl

open EthLib.Cryptography.Bls (BlsError)

def finish (u z x : Fp2 F) (r₁ r₂ : Option (Fp2 F)) : Except BlsError (Fp2 F × Fp2 F) :=
  match r₁ with
  | some y => .ok (x, oriented u y)
  | none =>
    match r₂ with
    | none => .error .notASquare
    | some y => .ok (z*x, oriented u y)

theorem roots_value (u z x : Fp2) (r₁ r₂ : Option Fp2) :
    chooseRoots (fromFp2 u) (fromFp2 z) (fromFp2 x) (r₁.map fromFp2) (r₂.map fromFp2) =
      (finish u z x r₁ r₂).toOption.map coordinates := by
  cases r₁ with
  | some y => exact congrArg (fun r => some (fromFp2 x,r)) (select_value u y)
  | none =>
    cases r₂ with
    | none => rfl
    | some y =>
      change some (product (fromFp2 z) (fromFp2 x), selectY (fromFp2 u) (fromFp2 y)) =
        some (fromFp2 (z*x),fromFp2 (oriented u y))
      rw [fp2_mul, select_value]

def polynomial (x : Fp2 F) := x*x*x + Aprime*x + Bprime

def candidates (u z x : Fp2 F) :=
  finish u z x (polynomial x).sqrt (polynomial (z*x)).sqrt

theorem choose_value (u z x : Fp2) :
    choose (fromFp2 u) (fromFp2 z) (fromFp2 x) = (candidates u z x).toOption.map coordinates := by
  rw [choose, ← fp2_mul, curve_value, curve_value, root_value, root_value]
  exact roots_value u z x (curveValue x).sqrt (curveValue (z*x)).sqrt

theorem candidates_reference (u : Fp2 F) :
    candidates u (Z*(u*u)) (candidate (Z*(u*u)*(Z*(u*u))+Z*(u*u))) = simpleSwu u := by
  delta candidates simpleSwu
  dsimp only [polynomial, candidate]
  generalize hz : Z * (u * u) = z
  generalize hx : (if (z*z+z).isZero then Bprime / (Z * Aprime) else
    (-Bprime / Aprime) * (EthLib.Cryptography.Fp2.one + (z*z+z).inverse)) = x
  cases (x*x*x + Aprime*x + Bprime).sqrt with
  | some => rfl
  | none =>
    dsimp only [finish]
    cases ((z*x)*(z*x)*(z*x) + Aprime*(z*x) + Bprime).sqrt <;> rfl

theorem plan_reference (u : Pair) (valid : reduced u) : plan u = reference u := by
  have eq := candidates_reference (toFp2 u)
  conv => lhs; rw [← encode_decode u valid]
  dsimp only [plan]
  rw [scaled_value, denominator_value, first_value, choose_value, eq, reference]

#print axioms increment_value
#print axioms scaled_value
#print axioms denominator_value
#print axioms zero_value
#print axioms exceptional_value
#print axioms regular_value
#print axioms first_value
#print axioms select_value
#print axioms roots_value
#print axioms choose_value
#print axioms candidates_reference
#print axioms plan_reference

end Crypto.BlsSimpleSwu
