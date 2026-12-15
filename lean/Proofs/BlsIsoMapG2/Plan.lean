import Reference.BlsIsoMapG2
import Proofs.BlsFp6Mul.EthLibAdapter
import EthLib.Cryptography.Proofs.Bls.Fp2

namespace Crypto.BlsIsoMapG2

open Crypto.BlsFp6Mul (Pair add subtract product nonresidue reduced coefficients canonical
  toFp fromFp toFp2 fromFp2 toFp6 fromFp6)
open Crypto.BlsFp6Neg (Element Value)
open Crypto.BlsFpNeg (modulus)
open EthLib.Base.ByteOrder (toLE ofLE)
open EthLib.Cryptography.Bls (Fp Fp2 Fp6)

def invert (a : Pair) : Pair :=
  Crypto.BlsFp2Inverse.reference ⟨toLE 48 a.1, toLE 48 a.2⟩

open EthLib.Cryptography.Bls (G2)
open EthLib.Cryptography.Bls.HashToCurve

inductive Parameter where
  | x | y | k10 | k11 | k12 | k13 | k20 | k21 | k30 | k31 | k32 | k33 | k40 | unit | k42
  deriving DecidableEq

def Parameter.table : Parameter → Bool
  | .x | .y => false
  | _ => true

abbrev Inputs := Parameter → Pair

def literal : Parameter → Fp2
  | .x | .y => 0
  | .k10 => k10
  | .k11 => k11
  | .k12 => k12
  | .k13 => k13
  | .k20 => k20
  | .k21 => k21
  | .k30 => k30
  | .k31 => k31
  | .k32 => k32
  | .k33 => k33
  | .k40 => k40
  | .unit => 1
  | .k42 => k42

def canonicalInputs (a : Inputs) : Prop :=
  (∀ i, reduced (a i)) ∧ ∀ i, i.table = true → a i = fromFp2 (literal i)

def inputs (v : Inputs) := v
def reference (v : Inputs) := referenceValue (v .x) (v .y)

inductive Operand where
  | input (index : Parameter)
  | work (index : Fin 8)
  deriving DecidableEq

inductive Operation where
  | square (value : Operand)
  | multiply (left right : Operand)
  | add (left right : Operand)
  | subtract (left right : Operand)
  | inverse (value : Operand)
  deriving DecidableEq

structure Site where
  output : Fin 8
  operation : Operation
  deriving DecidableEq

/-- The common denominator is inverted once. Its product with its reciprocal
    simultaneously selects the infinity coordinates for both zero cases. -/
def plan : List Site :=
  [⟨0, .square (.input .x)⟩,
   ⟨1, .multiply (.work 0) (.input .x)⟩,
   ⟨2, .multiply (.input .k13) (.work 1)⟩,
   ⟨6, .multiply (.input .k12) (.work 0)⟩,
   ⟨7, .add (.work 2) (.work 6)⟩,
   ⟨6, .multiply (.input .k11) (.input .x)⟩,
   ⟨5, .add (.work 7) (.work 6)⟩,
   ⟨2, .add (.work 5) (.input .k10)⟩,
   ⟨6, .multiply (.input .k21) (.input .x)⟩,
   ⟨5, .add (.work 0) (.work 6)⟩,
   ⟨3, .add (.work 5) (.input .k20)⟩,
   ⟨4, .multiply (.input .k33) (.work 1)⟩,
   ⟨6, .multiply (.input .k32) (.work 0)⟩,
   ⟨7, .add (.work 4) (.work 6)⟩,
   ⟨6, .multiply (.input .k31) (.input .x)⟩,
   ⟨5, .add (.work 7) (.work 6)⟩,
   ⟨4, .add (.work 5) (.input .k30)⟩,
   ⟨6, .multiply (.input .k42) (.work 0)⟩,
   ⟨7, .add (.work 1) (.work 6)⟩,
   ⟨5, .add (.input .k20) (.input .k20)⟩,
   ⟨6, .add (.work 5) (.input .k20)⟩,
   ⟨0, .multiply (.work 6) (.input .x)⟩,
   ⟨6, .add (.work 7) (.work 0)⟩,
   ⟨5, .add (.work 6) (.input .k40)⟩,
   ⟨0, .multiply (.work 3) (.work 5)⟩,
   ⟨1, .inverse (.work 0)⟩,
   ⟨7, .multiply (.work 0) (.work 1)⟩,
   ⟨0, .subtract (.input .unit) (.work 7)⟩,
   ⟨6, .multiply (.input .y) (.work 4)⟩,
   ⟨4, .multiply (.work 3) (.work 6)⟩,
   ⟨3, .multiply (.work 4) (.work 1)⟩,
   ⟨6, .multiply (.work 2) (.work 5)⟩,
   ⟨2, .multiply (.work 6) (.work 1)⟩,
   ⟨5, .add (.work 2) (.work 0)⟩,
   ⟨6, .add (.work 3) (.work 0)⟩]

def Operand.read (input : Parameter → Pair) (work : Fin 8 → Option Pair) : Operand → Option Pair
  | .input i => some (input i)
  | .work i => work i

def Operation.evaluate (input : Parameter → Pair) (work : Fin 8 → Option Pair) :
    Operation → Option Pair
  | .square a => (fun x => product x x) <$> a.read input work
  | .multiply a b => product <$> a.read input work <*> b.read input work
  | .add a b => Crypto.BlsFp6Mul.add <$> a.read input work <*> b.read input work
  | .subtract a b => Crypto.BlsFp6Mul.subtract <$> a.read input work <*> b.read input work
  | .inverse a => invert <$> a.read input work

def runPlan (input : Parameter → Pair) (work : Fin 8 → Option Pair) :
    List Site → Option (Fin 8 → Option Pair)
  | [] => some work
  | site :: rest => do
    let result ← site.operation.evaluate input work
    runPlan input (fun i => if i = site.output then some result else work i) rest

def outputs (work : Fin 8 → Option Pair) : Option Value := do
  let a ← work 5
  let b ← work 6
  let c ← work 7
  pure (a, b, c)

private theorem fromFp_injective : Function.Injective fromFp := by
  intro a b equal
  have limbs : a.limbs = b.limbs := EthLib.Cryptography.Montgomery.Limbs.val_injective equal
  cases a
  cases b
  cases limbs
  rfl

private theorem decodedFp (a : Fp) : toFp (fromFp a) = a :=
  fromFp_injective ((Crypto.BlsFp6Mul.fromFp_toFp _).trans (Nat.mod_eq_of_lt a.lt))

private theorem decodedFp2 (a : Fp2) : toFp2 (fromFp2 a) = a := by
  cases a with
  | mk a b =>
    simp only [fromFp2, toFp2, decodedFp]

set_option exponentiation.threshold 384 in
private theorem bytes_value (n : Nat) (bound : n < modulus) : ofLE (toLE 48 n) = n := by
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt (Nat.lt_trans bound (by decide))

private theorem fp2_inverse (a : Fp2) : invert (fromFp2 a) = fromFp2 a.inverse := by
  unfold invert Crypto.BlsFp2Inverse.reference
  change fromFp2 ((toFp2 (ofLE (toLE 48 (fromFp a.c0)), ofLE (toLE 48 (fromFp a.c1)))).inverse) = _
  rw [bytes_value (fromFp a.c0) a.c0.lt, bytes_value (fromFp a.c1) a.c1.lt]
  change fromFp2 ((toFp2 (fromFp2 a)).inverse) = _
  rw [decodedFp2]

private theorem common_field {K T : Type} [Field K] (mk : K → K → K → T)
    (xn xd yn yd y : K) (a b : Bool) (ha : a = true ↔ xd = 0) (hb : b = true ↔ yd = 0) :
    let t := (xd * yd)⁻¹
    let z := xd * yd * t
    mk (xn * yd * t + (1 - z)) (xd * (y * yn) * t + (1 - z)) z =
      if a || b then mk 1 1 0 else mk (xn / xd) (y * yn / yd) 1 := by
  by_cases hx : xd = 0
  · simp [ha.mpr hx, hx]
  by_cases hy : yd = 0
  · simp [hb.mpr hy, hy]
  simp only [Bool.eq_false_iff.mpr (mt ha.mp hx), Bool.eq_false_iff.mpr (mt hb.mp hy),
    Bool.false_or, Bool.false_eq_true, if_false, mul_inv_cancel₀ (mul_ne_zero hx hy), sub_self, add_zero]
  simp only [mul_inv_rev, div_eq_mul_inv]
  rw [← mul_assoc (xn * yd), mul_assoc xn yd, mul_inv_cancel₀ hy, mul_one,
    mul_comm xd (y * yn), mul_comm (yd⁻¹), ← mul_assoc ((y * yn) * xd), mul_assoc (y * yn), mul_inv_cancel₀ hx, mul_one]

private theorem shared_inverse (xn xd yn yd y : Fp2) :
    let t := (xd * yd).inverse
    let z := xd * yd * t
    (⟨xn * yd * t + (1 - z), xd * (y * yn) * t + (1 - z), z⟩ : G2) =
      if xd.isZero || yd.isZero then EthLib.Cryptography.Bls.G1.zero else ⟨xn / xd, y * yn / yd, 1⟩ := by
  exact common_field (K := Fp2) (T := G2) (fun x y z => ⟨x, y, z⟩) xn xd yn yd y
    xd.isZero yd.isZero Fp2.isZero_iff Fp2.isZero_iff

private theorem triple : (k20 + k20 + k20 : Fp2) = k41 := by
  apply Fp2.ext <;> apply Fp.ext <;>
    simp only [Fp2.add_c0, Fp2.add_c1, k20, k41, EthLib.Cryptography.Fp2.ofNats,
      Fp.baseField_ofNat, Fp.val_add, Fp.val_ofNat] <;> decide +kernel

private def formula (a : Inputs) : Value :=
  let v0 := product (a .x) (a .x)
  let v1 := product (v0) (a .x)
  let v2 := product (a .k13) (v1)
  let v6 := product (a .k12) (v0)
  let v7 := add (v2) (v6)
  let v6 := product (a .k11) (a .x)
  let v5 := add (v7) (v6)
  let v2 := add (v5) (a .k10)
  let v6 := product (a .k21) (a .x)
  let v5 := add (v0) (v6)
  let v3 := add (v5) (a .k20)
  let v4 := product (a .k33) (v1)
  let v6 := product (a .k32) (v0)
  let v7 := add (v4) (v6)
  let v6 := product (a .k31) (a .x)
  let v5 := add (v7) (v6)
  let v4 := add (v5) (a .k30)
  let v6 := product (a .k42) (v0)
  let v7 := add (v1) (v6)
  let v5 := add (a .k20) (a .k20)
  let v6 := add (v5) (a .k20)
  let v0 := product (v6) (a .x)
  let v6 := add (v7) (v0)
  let v5 := add (v6) (a .k40)
  let v0 := product (v3) (v5)
  let v1 := invert (v0)
  let v7 := product (v0) (v1)
  let v0 := subtract (a .unit) (v7)
  let v6 := product (a .y) (v4)
  let v4 := product (v3) (v6)
  let v3 := product (v4) (v1)
  let v6 := product (v2) (v5)
  let v2 := product (v6) (v1)
  let v5 := add (v2) (v0)
  let v6 := add (v3) (v0)
  (v5, v6, v7)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private theorem plan_formula (a : Inputs) (work : Fin 8 → Option Pair) :
    (runPlan a work plan).bind outputs = some (formula a) := rfl

private def common (x y : Fp2) : G2 :=
  let x2 := x * x
  let x3 := x2 * x
  let xn := k13 * x3 + k12 * x2 + k11 * x + k10
  let xd := x2 + k21 * x + k20
  let yn := k33 * x3 + k32 * x2 + k31 * x + k30
  let yd := x3 + k42 * x2 + (k20 + k20 + k20) * x + k40
  let t := (xd * yd).inverse
  let z := xd * yd * t
  ⟨xn * yd * t + (1 - z), xd * (y * yn) * t + (1 - z), z⟩

set_option maxHeartbeats 2000000 in
private theorem common_eq (x y : Fp2) : common x y = isoMapG2 x y := by
  unfold common
  rw [triple]
  exact shared_inverse _ _ _ _ _

set_option maxHeartbeats 4000000 in
theorem plan_reference (a : Inputs) (valid : canonicalInputs a) (work : Fin 8 → Option Pair) :
    (runPlan (inputs a) work plan).bind outputs = some (reference a) := by
  have decode (i : Parameter) : fromFp2 (toFp2 (a i)) = a i :=
    Prod.ext ((Crypto.BlsFp6Mul.fromFp_toFp _).trans (Nat.mod_eq_of_lt (valid.1 i).1))
      ((Crypto.BlsFp6Mul.fromFp_toFp _).trans (Nat.mod_eq_of_lt (valid.1 i).2))
  rw [plan_formula]
  unfold reference referenceValue
  rw [← common_eq]
  simp only [inputs, formula, coordinates, common, Crypto.BlsFp6Mul.fp2_add,
    Crypto.BlsFp6Mul.fp2_sub, Crypto.BlsFp6Mul.fp2_mul, ← fp2_inverse, decode,
    valid.2 .k10 rfl,
    valid.2 .k11 rfl,
    valid.2 .k12 rfl,
    valid.2 .k13 rfl,
    valid.2 .k20 rfl,
    valid.2 .k21 rfl,
    valid.2 .k30 rfl,
    valid.2 .k31 rfl,
    valid.2 .k32 rfl,
    valid.2 .k33 rfl,
    valid.2 .k40 rfl,
    valid.2 .unit rfl,
    valid.2 .k42 rfl, literal]

end Crypto.BlsIsoMapG2
