import Reference.BlsPsi
import Proofs.BlsPsi2.Arithmetic
import Reference.BlsFp2Mul

namespace Crypto.BlsPsi

open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp6Mul (fromFp fromFp2 fromFp_toFp product fp2_mul fp2_sub)
open Crypto.BlsFp6MulV (representative)
open Crypto.BlsG2Neg (Point Valid ValidCoordinate)
open Crypto.BlsPsi2 (Coordinate Coordinates encode atInfinity montgomeryOne coefficientNeg)
open EthLib.Cryptography.Bls (Fp Fp2)
open EthLib.Cryptography.Bls.HashToCurve (psi c1Psi c2Psi)

def xMultiplier : Coordinate :=
  (0x0, 0x14e56d3f1564853a14e4f04fe2db9068a20d1b8c7e88102450880866309b7e2c2af322533285a5d5890dc9e4867545c3)

def yMultiplier : Coordinate :=
  (0xbd592fc7d825ec81d794e4fac7cf0b992ad2afd19103e18382844c88b6237324294213d86c181833e2f585da55c9ad1, 0xe2b7eedbbfd87d22da2596696cebc1dd1ca2087da74d4a72f088dd86b4ebef1dc17dec12a927e7c7bcfa7a25aa30fda)

def conjugate (a : Coordinate) : Coordinate := (a.1, coefficientNeg a.2)

def plan (point : Point) : Coordinates :=
  if atInfinity point then
    (representative point.x, representative point.y, (0, 0))
  else
    let (x, y) := Crypto.BlsG2Affine.reference point
    (product xMultiplier (conjugate x), product yMultiplier (conjugate y), (montgomeryOne, 0))

private theorem coordinate_roundtrip (a : Crypto.BlsFp2Add.Element) (valid : ValidCoordinate a) :
    fromFp2 (Crypto.BlsFp6Mul.toFp2 (representative a)) = representative a :=
  Prod.ext ((fromFp_toFp _).trans (Nat.mod_eq_of_lt valid.1))
    ((fromFp_toFp _).trans (Nat.mod_eq_of_lt valid.2))

private theorem zero_value (a : Fp) : fromFp a = 0 ↔ a.isZero = true := by
  rw [Fp.isZero_iff]
  have zero : fromFp (0 : Fp) = 0 := by decide +kernel
  exact ⟨fun equal => BlsFpSqrt.fromFp_injective (equal.trans zero.symm),
    fun equal => (congrArg fromFp equal).trans zero⟩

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

private theorem affine_one : fromFp2 (Fp2.one : Fp2) = (montgomeryOne, 0) := by decide +kernel

private def encodedPower (base : Coordinate) (exponent : Nat) : Coordinate :=
  if exponent = 0 then (montgomeryOne,0)
  else
    let half := encodedPower (product base base) (exponent/2)
    if exponent % 2 = 1 then product base half else half
termination_by exponent
decreasing_by omega

private theorem encoded_power (a : Fp2) (e : Nat) :
    fromFp2 (EthLib.Cryptography.Fp2.powNat a e) = encodedPower (fromFp2 a) e := by
  induction e using Nat.strong_induction_on generalizing a with
  | h n smaller =>
    rw [EthLib.Cryptography.Fp2.powNat,encodedPower]
    by_cases zero : n = 0
    · rw [if_pos zero,if_pos zero,affine_one]
    · rw [if_neg zero,if_neg zero]
      have half := smaller (n/2) (by omega) (a*a)
      by_cases odd : n % 2 = 1
      · rw [if_pos odd,if_pos odd,fp2_mul,half,fp2_mul]
      · rw [if_neg odd,if_neg odd,half,fp2_mul]

private theorem repr_injective : Function.Injective (fromFp2 : Fp2 → Coordinate) := by
  intro a b h
  obtain ⟨a0,a1⟩ := a
  obtain ⟨b0,b1⟩ := b
  change (fromFp a0,fromFp a1) = (fromFp b0,fromFp b1) at h
  obtain ⟨h0,h1⟩ := Prod.mk.inj h
  rw [BlsFpSqrt.fromFp_injective h0,BlsFpSqrt.fromFp_injective h1]

private def oneI : Fp2 := ⟨1,1⟩

private def xPower : Coordinate :=
  (0x0, 0x18f020655463874103f97d6e83d050d28eb60ebe01bacb9e587042afd3851b955dab22461fcda5d2cd03c9e48671f071)

private def yPower : Coordinate :=
  (0xe2b7eedbbfd87d22da2596696cebc1dd1ca2087da74d4a72f088dd86b4ebef1dc17dec12a927e7c7bcfa7a25aa30fda, 0xe2b7eedbbfd87d22da2596696cebc1dd1ca2087da74d4a72f088dd86b4ebef1dc17dec12a927e7c7bcfa7a25aa30fda)

private theorem one_i_encoding : fromFp2 oneI = (montgomeryOne,montgomeryOne) := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem x_constant : fromFp2 (c1Psi : Fp2) = xMultiplier := by
  have power : EthLib.Cryptography.Fp2.powNat oneI ((Fp.modulus-1)/3) = Crypto.BlsFp6Mul.toFp2 xPower := by
    apply repr_injective
    rw [encoded_power,one_i_encoding]
    have evaluated : encodedPower (montgomeryOne,montgomeryOne) ((Fp.modulus-1)/3) = xPower := by decide +kernel
    rw [evaluated]
    exact (show fromFp2 (Crypto.BlsFp6Mul.toFp2 xPower) = xPower by decide +kernel).symm
  change fromFp2 (EthLib.Cryptography.Fp2.powNat oneI ((Fp.modulus-1)/3)).inverse = _
  rw [power]
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem y_constant : fromFp2 (c2Psi : Fp2) = yMultiplier := by
  have power : EthLib.Cryptography.Fp2.powNat oneI ((Fp.modulus-1)/2) = Crypto.BlsFp6Mul.toFp2 yPower := by
    apply repr_injective
    rw [encoded_power,one_i_encoding]
    have evaluated : encodedPower (montgomeryOne,montgomeryOne) ((Fp.modulus-1)/2) = yPower := by decide +kernel
    rw [evaluated]
    exact (show fromFp2 (Crypto.BlsFp6Mul.toFp2 yPower) = yPower by decide +kernel).symm
  change fromFp2 (EthLib.Cryptography.Fp2.powNat oneI ((Fp.modulus-1)/2)).inverse = _
  rw [power]
  decide +kernel

private theorem encoded_negation (a : Fp) : fromFp (-a) = (modulus - fromFp a) % modulus := by
  open EthLib.Cryptography.Montgomery in
  change Limbs.val (subLimbs Fp.params Fp.zero.limbs a.limbs) = _
  rw [EthLib.Cryptography.Montgomery.subLimbs_spec Fp.params Fp.zero.lt a.lt]
  have zero : EthLib.Cryptography.Montgomery.Limbs.val Fp.zero.limbs = 0 := by decide +kernel
  rw [zero]
  rfl

private theorem conjugate_bridge (a : Fp2) : fromFp2 a.conjugate = conjugate (fromFp2 a) := by
  change (fromFp a.c0,fromFp (-a.c1)) = (fromFp a.c0,coefficientNeg (fromFp a.c1))
  apply congrArg (Prod.mk (fromFp a.c0))
  rw [encoded_negation]
  unfold coefficientNeg
  by_cases equal : fromFp a.c1 = 0
  · simp [equal]
  · rw [if_neg equal,Nat.mod_eq_of_lt (Nat.sub_lt BlsFpNeg.modulus_positive (Nat.pos_of_ne_zero equal))]

theorem native_product (a b : Crypto.BlsFp2Add.Element) :
    Crypto.BlsFp2Mul.reference a b = product (representative a) (representative b) := rfl

theorem plan_eq_reference (point : Point) (valid : Valid point) : plan point = reference point := by
  rw [plan, reference, psi, ← field_infinity point valid]
  cases hz : atInfinity point
  · simp only [Bool.false_eq_true,if_false,Crypto.BlsG2Affine.reference,encode,fp2_mul,
      conjugate_bridge,x_constant,y_constant,affine_one]
  · simp only [if_true,encode,Crypto.BlsG2Affine.decode]
    have z := beq_iff_eq.mp (show (representative point.z == (0,0)) = true from hz)
    rw [coordinate_roundtrip point.x valid.1,coordinate_roundtrip point.y valid.2.1,
      coordinate_roundtrip point.z valid.2.2,z]

end Crypto.BlsPsi
