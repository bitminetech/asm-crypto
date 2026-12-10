import Reference.BlsG1Uncompress
import Reference.BlsFpAdd
import Reference.BlsFpFromBytes
import Reference.BlsFpSignBit
import Proofs.BlsFp2Sqrt.Montgomery

namespace Crypto.BlsG1Uncompress

set_option maxRecDepth 15000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 512

open Crypto.BlsFpNeg (FieldElement modulus)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsG1Neg (Point)
open EthLib.Base (packBytes)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open EthLib.Cryptography.Bls (BlsError Fp G1 tailAllZero)
open EthLib.Cryptography.Montgomery (Limbs subLimbs subLimbs_spec)

private def fieldBytes (a : Fp) : FieldElement := toLE 48 (fromFp a)

theorem field_value (a : Fp) : ofLE (fieldBytes a) = fromFp a := by
  rw [fieldBytes, ofLE_toLE, Nat.mod_eq_of_lt]
  exact a.lt.trans (by decide +kernel : modulus < 256 ^ 48)

theorem field_canonical (a : Fp) : Crypto.BlsFpNeg.Valid (fieldBytes a) := by
  unfold Crypto.BlsFpNeg.Valid
  rw [field_value]
  exact a.lt

private def one : FieldElement := toLE 48 (2 ^ 384 % modulus)
private def four : FieldElement := toLE 48 (4 * 2 ^ 384 % modulus)

private theorem one_eq : one = fieldBytes Fp.one := by
  unfold one fieldBytes
  congr 1

private theorem four_eq : four = fieldBytes (Fp.ofNat 4) := by
  unfold four fieldBytes fromFp
  rw [BlsFpFromBytes.limb_value]

private theorem mul_eq (a b : Fp) :
    BlsFpMul.referenceBytes (fieldBytes a) (fieldBytes b) = fieldBytes (a * b) := by
  unfold BlsFpMul.referenceBytes
  rw [field_value, field_value, BlsFp2Sqrt.mul_value]
  rfl

private theorem add_eq (a b : Fp) :
    toLE 48 (BlsFpAdd.reference (fieldBytes a) (fieldBytes b)) = fieldBytes (a + b) := by
  unfold BlsFpAdd.reference
  rw [field_value, field_value, BlsFp2Sqrt.add_value]
  rfl

private theorem neg_eq (a : Fp) : toLE 48 (BlsFpNeg.reference (fieldBytes a)) = fieldBytes (-a) := by
  unfold BlsFpNeg.reference
  rw [field_value]
  apply congrArg (toLE 48)
  change (modulus - fromFp a) % modulus = Limbs.val (subLimbs Fp.params Fp.zero.limbs a.limbs)
  rw [subLimbs_spec Fp.params Fp.zero.lt a.lt, show Limbs.val Fp.zero.limbs = 0 by decide +kernel]
  rfl

private theorem sign_eq (a : Fp) :
    BlsFpSignBit.reference (fieldBytes a) = BitVec.ofNat 64 (Fp.signBit a).toNat := by
  have decoded : BlsFpCanonical.decode (fieldBytes a) (field_canonical a) = a := by
    apply BlsFpSqrt.fromFp_injective
    unfold BlsFpCanonical.decode fromFp
    rw [Limbs.val_ofNat, field_value]
    exact Nat.mod_eq_of_lt (a.lt.trans (by decide +kernel : modulus < 2 ^ (32 * 12)))
  have valid : ofLE (fieldBytes a) < modulus := field_canonical a
  unfold BlsFpSignBit.reference
  rw [dif_pos valid, decoded]

/-- The two products and one addition performed by the native finite path. -/
def rhs (x : FieldElement) : FieldElement :=
  let square := BlsFpMul.referenceBytes x x
  let cube := BlsFpMul.referenceBytes square x
  toLE 48 (BlsFpAdd.reference cube four)

theorem rhs_eq (x : Fp) : rhs (fieldBytes x) = fieldBytes (x * x * x + Fp.ofNat 4) := by
  dsimp only [rhs]
  rw [mul_eq, mul_eq, four_eq, add_eq]

private def finish (x : FieldElement) (sign : Bool) (value : Nat) : Point :=
  let y := toLE 48 value
  ⟨x, if BlsFpSignBit.reference y = BitVec.ofNat 64 sign.toNat then y
    else toLE 48 (BlsFpNeg.reference y), one⟩

private def finite (input : FieldElement) (sign : Bool) : Option Point :=
  (BlsFpFromBytes.reference input).bind fun x =>
    (BlsFpSqrt.reference (ofLE (rhs x))).map (finish x sign)

private theorem sign_compare (a b : Bool) :
    (BitVec.ofNat 64 a.toNat = BitVec.ofNat 64 b.toNat) ↔ a = b := by
  cases a <;> cases b <;> decide

def rootSpec (x : Fp) (sign : Prop) [Decidable sign] (root : Except BlsError Fp) : Except BlsError (G1 Fp) :=
  match root with
  | .error _ => .error .invalidG1Point
  | .ok y => .ok ⟨x, if (y.signBit = true) = sign then y else -y, Fp.one⟩

def specTail (x : Fp) (sign : Prop) [Decidable sign] : Except BlsError (G1 Fp) :=
  rootSpec x sign (Fp.sqrt (x * x * x + Fp.ofNat 4))

def parseThen (raw : Except BlsError Fp) (tail : Fp → Except BlsError (G1 Fp)) : Except BlsError (G1 Fp) :=
  match raw with
  | .error _ => .error .invalidG1Point
  | .ok x => tail x

def finiteSpec (raw : Except BlsError Fp) (sign : Prop) [Decidable sign] : Except BlsError (G1 Fp) :=
  parseThen raw (fun x => specTail x sign)

private theorem finish_eq (x : Fp) (sign : Prop) [Decidable sign] (root : Except BlsError Fp) :
    (root.toOption.map fromFp).map (finish (fieldBytes x) (decide sign)) =
      (rootSpec x sign root).toOption.map encodePoint := by
  cases root with
  | error => rfl
  | ok y =>
    simp only [Except.toOption, Option.map_some, rootSpec]
    unfold finish
    change some (Point.mk (fieldBytes x) (if BlsFpSignBit.reference (fieldBytes y) = BitVec.ofNat 64 (decide sign).toNat
      then fieldBytes y else toLE 48 (BlsFpNeg.reference (fieldBytes y))) one) =
      some (encodePoint ⟨x, if (y.signBit = true) = sign then y else -y, Fp.one⟩)
    rw [sign_eq, one_eq]
    have same : (y.signBit = decide sign) ↔ ((y.signBit = true) = sign) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, propext_iff]
    by_cases selected : y.signBit = decide sign
    · rw [if_pos ((sign_compare _ _).mpr selected), if_pos (same.mp selected)]
      rfl
    · rw [if_neg (fun h => selected ((sign_compare _ _).mp h)),
        if_neg (fun h => selected (same.mpr h)), neg_eq]
      rfl

private theorem sqrt_eq (x : Fp) :
    BlsFpSqrt.reference (ofLE (fieldBytes x)) = (Fp.sqrt x).toOption.map fromFp := by
  rw [field_value]
  unfold BlsFpSqrt.reference
  rw [BlsFp2Sqrt.roundtrip]

private theorem sqrt_rhs_eq (x : Fp) :
    BlsFpSqrt.reference (ofLE (rhs (fieldBytes x))) =
      (Fp.sqrt (x * x * x + Fp.ofNat 4)).toOption.map fromFp := by
  rw [rhs_eq, sqrt_eq]

private theorem finite_ok (x : Fp) (sign : Prop) [Decidable sign] :
    (BlsFpSqrt.reference (ofLE (rhs (fieldBytes x)))).map (finish (fieldBytes x) (decide sign)) =
      (rootSpec x sign (Fp.sqrt (x * x * x + Fp.ofNat 4))).toOption.map encodePoint :=
  (congrArg (Option.map (finish (fieldBytes x) (decide sign))) (sqrt_rhs_eq x)).trans
    (finish_eq x sign (Fp.sqrt (x * x * x + Fp.ofNat 4)))

private theorem parse_then (parsed : Except BlsError Fp) (run : FieldElement → Option Point)
    (tail : Fp → Except BlsError (G1 Fp))
    (agree : ∀ x, run (fieldBytes x) = (tail x).toOption.map encodePoint) :
    (parsed.toOption.map fieldBytes).bind run = (parseThen parsed tail).toOption.map encodePoint := by
  cases parsed with
  | error => rfl
  | ok x => exact agree x

private theorem finite_agrees (parsed : Except BlsError Fp) (sign : Prop) [Decidable sign] :
    (parsed.toOption.map fieldBytes).bind (fun x =>
      (BlsFpSqrt.reference (ofLE (rhs x))).map (finish x (decide sign))) =
      (finiteSpec parsed sign).toOption.map encodePoint :=
  parse_then parsed _ (fun x => specTail x sign) (fun x => finite_ok x sign)

private theorem finite_eq (input : FieldElement) (sign : Prop) [Decidable sign] :
    finite input (decide sign) = (finiteSpec (Fp.fromBytesBE (packBytes input)) sign).toOption.map encodePoint :=
  finite_agrees (Fp.fromBytesBE (packBytes input)) sign

private def selectEncoding (head : UInt8) (tailZero : Bool) (decoded : Option Point) : Option Point :=
  if head &&& 0x80 = 0 then none
  else if head &&& 0x40 = 0 then decoded
  else if head = 0xc0 ∧ tailZero = true then some ⟨one, one, toLE 48 0⟩
  else none

def specEncoding (head : UInt8) (tailZero : Bool) (decoded : Except BlsError (G1 Fp)) : Except BlsError (G1 Fp) :=
  let isCompressed : Prop := head &&& 0x80 ≠ 0
  let isInfinity : Prop := head &&& 0x40 ≠ 0
  let ySign : Prop := head &&& 0x20 ≠ 0
  if !isCompressed then .error .invalidG1Point
  else if isInfinity then
    if ySign || head ≠ 0xc0 || !tailZero then .error .invalidG1Point
    else .ok G1.zero
  else decoded

/-- All branches of the native wrapper, with the checked field callees left explicit. -/
def schedule (input : FieldElement) : Option Point :=
  let head := input[0]
  selectEncoding head (tailAllZero (packBytes input) 1)
    (finite (input.set 0 (head &&& 0x1f)) (head &&& 0x20 ≠ 0))

private theorem infinity_eq : encodePoint (G1.zero : G1 Fp) = ⟨one, one, toLE 48 0⟩ := by
  rw [one_eq]
  change Point.mk (fieldBytes Fp.one) (fieldBytes Fp.one) (fieldBytes Fp.zero) = _
  simp only [fieldBytes, show fromFp Fp.zero = 0 by decide +kernel]

private theorem encoding_agrees (head : UInt8) (tailZero : Bool) (native : Option Point)
    (spec : Except BlsError (G1 Fp)) (equal : native = spec.toOption.map encodePoint) :
    selectEncoding head tailZero native = (specEncoding head tailZero spec).toOption.map encodePoint := by
  unfold selectEncoding specEncoding
  dsimp only
  by_cases compressed : head &&& 0x80 = 0
  · have rejected : (!decide (head &&& 0x80 ≠ 0)) = true := by simp [compressed]
    rw [if_pos compressed, if_pos rejected]
    rfl
  have accepted : (!decide (head &&& 0x80 ≠ 0)) ≠ true := by simp [compressed]
  rw [if_neg compressed, if_neg accepted]
  by_cases infinity : head &&& 0x40 = 0
  · rw [if_pos infinity, if_neg (not_not_intro infinity)]
    exact equal
  · rw [if_neg infinity, if_pos infinity]
    by_cases canonical : head = 0xc0
    · have noSign : decide (head &&& 0x20 ≠ 0) = false := by rw [canonical]; decide
      have validHeader : decide (head ≠ 0xc0) = false := by simp [canonical]
      rw [noSign, validHeader, canonical]
      cases tailZero with
      | false => rfl
      | true =>
        rw [if_pos (show (192 : UInt8) = 192 ∧ true = true from ⟨rfl, rfl⟩)]
        exact (congrArg some infinity_eq).symm
    · have rejected : (decide (head &&& 0x20 ≠ 0) || decide (head ≠ 0xc0) || !tailZero) = true := by simp [canonical]
      rw [if_neg (fun h => canonical h.1), if_pos rejected]
      rfl

def parsedSpec (input : FieldElement) : Except BlsError (G1 Fp) :=
  let head := input[0]
  finiteSpec (Fp.fromBytesBE (packBytes (input.set 0 (head &&& 0x1f)))) (head &&& 0x20 ≠ 0)

theorem schedule_eq_cases (input : FieldElement) : schedule input =
    (specEncoding input[0] (tailAllZero (packBytes input) 1) (parsedSpec input)).toOption.map encodePoint :=
  encoding_agrees input[0] (tailAllZero (packBytes input) 1)
    (finite (input.set 0 (input[0] &&& 0x1f)) (input[0] &&& 0x20 ≠ 0)) (parsedSpec input)
    (finite_eq (input.set 0 (input[0] &&& 0x1f)) (input[0] &&& 0x20 ≠ 0))

theorem schedule_uncompressed (input : FieldElement) (bad : input[0] &&& 0x80 = 0) :
    schedule input = none := by
  simp [schedule, selectEncoding, bad]

theorem schedule_infinity (input : FieldElement) (compressed : input[0] &&& 0x80 ≠ 0)
    (infinity : input[0] &&& 0x40 ≠ 0) :
    schedule input = if input[0] = 0xc0 ∧ tailAllZero (packBytes input) 1 = true
      then some ⟨toLE 48 (2 ^ 384 % modulus), toLE 48 (2 ^ 384 % modulus), toLE 48 0⟩ else none := by
  simp [schedule, selectEncoding, compressed, infinity, one]

theorem schedule_finite (input : FieldElement) (compressed : input[0] &&& 0x80 ≠ 0)
    (finiteFlag : input[0] &&& 0x40 = 0) :
    schedule input = (BlsFpFromBytes.reference (input.set 0 (input[0] &&& 0x1f))).bind
      (fun x => (BlsFpSqrt.reference (ofLE (rhs x))).map (fun root =>
        let y := toLE 48 root
        ⟨x, if BlsFpSignBit.reference y = BitVec.ofNat 64 (decide (input[0] &&& 0x20 ≠ 0)).toNat
            then y else toLE 48 (BlsFpNeg.reference y), toLE 48 (2 ^ 384 % modulus)⟩)) := by
  simp only [schedule, selectEncoding, if_neg compressed, if_pos finiteFlag, finite]
  rfl

end Crypto.BlsG1Uncompress
