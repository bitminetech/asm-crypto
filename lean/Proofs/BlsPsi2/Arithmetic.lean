import Reference.BlsPsi2
import Proofs.BlsG2Affine.Arithmetic
import Reference.BlsFpSqrt

namespace Crypto.BlsPsi2

open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Mul (subtract)
open Crypto.BlsFpMul (referenceValue)
open Crypto.BlsFp6Mul (toFp fromFp fromFp2 fromFp_toFp fp2_sub)
open Crypto.BlsFp6MulV (representative)
open Crypto.BlsG2Neg (Point Valid ValidCoordinate)
open EthLib.Cryptography.Bls (G2 Fp Fp2)
open EthLib.Cryptography.Bls.HashToCurve (c1Psi2 psi2)

def scalar : Nat :=
  0x18f020655463874103f97d6e83d050d28eb60ebe01bacb9e587042afd3851b955dab22461fcda5d2cd03c9e48671f071

def montgomeryOne : Nat :=
  0x15f65ec3fa80e4935c071a97a256ec6d77ce5853705257455f48985753c758baebf4000bc40c0002760900000002fffd

def coefficientNeg (n : Nat) : Nat := if n = 0 then 0 else modulus - n

def scale (p : Coordinate) : Coordinate :=
  (referenceValue p.1 scalar, referenceValue p.2 scalar)

def negate (p : Coordinate) : Coordinate :=
  (coefficientNeg p.1, coefficientNeg p.2)

def atInfinity (point : Point) : Bool := representative point.z == (0, 0)

def plan (point : Point) : Coordinates :=
  if atInfinity point then
    (representative point.x, representative point.y, (0, 0))
  else
    let (x, y) := Crypto.BlsG2Affine.reference point
    (scale x, negate y, (montgomeryOne, 0))

private theorem coordinate_roundtrip (a : Crypto.BlsFp2Add.Element) (valid : ValidCoordinate a) :
    fromFp2 (Crypto.BlsFp6Mul.toFp2 (representative a)) = representative a :=
  Prod.ext ((fromFp_toFp _).trans (Nat.mod_eq_of_lt valid.1))
    ((fromFp_toFp _).trans (Nat.mod_eq_of_lt valid.2))

private theorem zero_value (a : Fp) : fromFp a = 0 ↔ a.isZero = true := by
  rw [Fp.isZero_iff]
  have zero : fromFp (0 : Fp) = 0 := by decide +kernel
  exact ⟨fun equal => BlsFpSqrt.fromFp_injective (equal.trans zero.symm),
    fun equal => (congrArg fromFp equal).trans zero⟩

private theorem mul_value (a b : Fp) : referenceValue (fromFp a) (fromFp b) = fromFp (a * b) := by
  have same := congrArg Prod.fst (BlsFp6Mul.fp2_mul ⟨a, 0⟩ ⟨b, 0⟩)
  change fromFp (a * b - (0 : Fp) * 0) =
    subtract (referenceValue (fromFp a) (fromFp b))
      (referenceValue (fromFp (0 : Fp)) (fromFp (0 : Fp))) at same
  rw [mul_zero, sub_zero, show fromFp (0 : Fp) = 0 by decide +kernel] at same
  simpa [referenceValue, subtract,
    Nat.mod_eq_of_lt (BlsFp2Mul.multiply_bound (fromFp a) (fromFp b))] using same.symm

set_option maxHeartbeats 4000000 in
private theorem field_infinity (point : Point) (valid : Valid point) :
    atInfinity point = (Crypto.BlsG2Affine.decode point).z.isZero := by
  let z : Fp2 := (Crypto.BlsG2Affine.decode point).z
  have round : fromFp2 z = representative point.z := coordinate_roundtrip point.z valid.2.2
  change (fromFp z.c0, fromFp z.c1) = ((representative point.z).1, (representative point.z).2) at round
  obtain ⟨z0, z1⟩ := Prod.mk.inj round
  change atInfinity point = z.isZero
  have check (z : Fp2) : z.isZero = (z.c0.isZero && z.c1.isZero) := rfl
  rw [check]
  apply Bool.eq_iff_iff.mpr
  rw [atInfinity, beq_iff_eq, Bool.and_eq_true, ← zero_value, ← zero_value, z0, z1]
  exact Prod.ext_iff

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
set_option exponentiation.threshold 1024 in
theorem scalar_binding : fromFp ((c1Psi2 : Fp2).c0) = scalar := by
  decide +kernel

private theorem scalar_imaginary : (c1Psi2 : Fp2).c1 = 0 := rfl

private theorem affine_one : fromFp2 (Fp2.one : Fp2) = (montgomeryOne, 0) := by decide +kernel

private theorem scale_bridge (a : Fp2) : fromFp2 ((c1Psi2 : Fp2) * a) = scale (fromFp2 a) := by
  have real : ((c1Psi2 : Fp2) * a).c0 = (c1Psi2 : Fp2).c0 * a.c0 := by
    change _ - (c1Psi2 : Fp2).c1 * a.c1 = _
    rw [scalar_imaginary,zero_mul,sub_zero]
  have imag : ((c1Psi2 : Fp2) * a).c1 = (c1Psi2 : Fp2).c0 * a.c1 := by
    change _ + (c1Psi2 : Fp2).c1 * a.c0 = _
    rw [scalar_imaginary,zero_mul,add_zero]
  refine Prod.ext ?_ ?_
  · change fromFp ((c1Psi2 : Fp2) * a).c0 = referenceValue (fromFp a.c0) scalar
    rw [real, mul_comm, ← mul_value, scalar_binding]
  · change fromFp ((c1Psi2 : Fp2) * a).c1 = referenceValue (fromFp a.c1) scalar
    rw [imag, mul_comm, ← mul_value, scalar_binding]

private theorem encoded_sub_zero (a : Nat) (bound : a < modulus) :
    subtract 0 a = coefficientNeg a := by
  unfold subtract coefficientNeg
  rw [Nat.zero_add]
  by_cases h : a = 0
  · simp [h]
  · rw [if_neg h,Nat.mod_eq_of_lt (by omega)]

set_option maxHeartbeats 4000000 in
private theorem neg_bridge (a : Fp2) : fromFp2 (-a) = negate (fromFp2 a) := by
  have zero : fromFp2 (0 : Fp2) = (0, 0) := by decide +kernel
  rw [← zero_sub,fp2_sub,zero]
  change (subtract 0 (fromFp a.c0), subtract 0 (fromFp a.c1)) =
    (coefficientNeg (fromFp a.c0), coefficientNeg (fromFp a.c1))
  exact congrArg₂ Prod.mk (encoded_sub_zero (fromFp a.c0) (BlsFpSqrt.fromFp_canonical a.c0))
    (encoded_sub_zero (fromFp a.c1) (BlsFpSqrt.fromFp_canonical a.c1))

theorem plan_eq_reference (point : Point) (valid : Valid point) : plan point = reference point := by
  rw [plan, reference, psi2, ← field_infinity point valid]
  cases hz : atInfinity point
  · simp only [Bool.false_eq_true, if_false, Crypto.BlsG2Affine.reference, encode, scale_bridge, neg_bridge, affine_one]
  · simp only [if_true, encode, Crypto.BlsG2Affine.decode, hz]
    have z := beq_iff_eq.mp (show (representative point.z == (0,0)) = true from hz)
    rw [coordinate_roundtrip point.x valid.1, coordinate_roundtrip point.y valid.2.1,
      coordinate_roundtrip point.z valid.2.2, z]

end Crypto.BlsPsi2
