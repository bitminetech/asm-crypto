import Proofs.KzgFrInverse.Scalar

namespace Crypto.Kzg.FrInverse

open Crypto.Kzg.FrMul (referenceValue)
open EthLib.Cryptography.Bls (Fr)

set_option maxRecDepth 12000
set_option maxHeartbeats 900000

attribute [local irreducible] encodeValue Fr.powNat

def appendBit (consumed : Nat) (bit : Bool) : Nat := consumed + consumed + bit.toNat

def bitsFromHigh (value : Nat) : Nat → List Bool
  | 0 => []
  | n + 1 => value.testBit n :: bitsFromHigh value n

def inverseBits : List Bool := bitsFromHigh inverseExponent 255

def updatePower (input accumulator : Nat) (bit : Bool) : Nat :=
  let squared := referenceValue accumulator accumulator
  if bit then referenceValue squared input else squared

theorem update_power (a : Fr) (consumed : Nat) (bit : Bool) :
    updatePower (encodeValue a) (encodeValue (Fr.powNat a consumed)) bit =
      encodeValue (Fr.powNat a (appendBit consumed bit)) := by
  unfold updatePower appendBit
  rw [encode_mul, ← Fr.powNat_add]
  cases bit
  · simp only [Bool.false_eq_true, if_false, Bool.toNat_false, Nat.add_zero]
  · simp only [if_true, Bool.toNat_true, encode_mul]
    exact congrArg encodeValue ((Fr.mul_comm _ _).trans (Fr.powNat_succ _ _).symm)

attribute [local irreducible] updatePower

private theorem fold_hom (evaluate : Nat → Nat) (step : Nat → Bool → Nat)
    (commutes : ∀ n bit, step (evaluate n) bit = evaluate (appendBit n bit))
    (bits : List Bool) (consumed : Nat) :
    bits.foldl step (evaluate consumed) = evaluate (bits.foldl appendBit consumed) := by
  induction bits generalizing consumed with
  | nil => rfl
  | cons first later ih =>
    rw [List.foldl_cons, List.foldl_cons, commutes]
    exact ih _

theorem fold_power (a : Fr) (bits : List Bool) (consumed : Nat) :
    bits.foldl (updatePower (encodeValue a)) (encodeValue (Fr.powNat a consumed)) =
      encodeValue (Fr.powNat a (bits.foldl appendBit consumed)) :=
  fold_hom (fun n => encodeValue (Fr.powNat a n)) (updatePower (encodeValue a))
    (update_power a) bits consumed

theorem inverse_exponent_bits :
    inverseExponent.testBit 255 = false ∧
    inverseBits.head? = some true ∧
    inverseBits.length = 255 ∧
    inverseBits.foldl appendBit 0 = inverseExponent := by
  decide +kernel

attribute [local irreducible] inverseBits inverseExponent

theorem inverse_value (a : Fr) :
    inverseBits.foldl (updatePower (encodeValue a)) (radix % Crypto.Kzg.FrSub.modulus) =
      encodeValue (Fr.inverse a) := by
  have initial : radix % Crypto.Kzg.FrSub.modulus = encodeValue (Fr.powNat a 0) :=
    encode_one.symm.trans (congrArg encodeValue (Fr.powNat_zero a).symm)
  calc
    _ = inverseBits.foldl (updatePower (encodeValue a)) (encodeValue (Fr.powNat a 0)) :=
      congrArg (fun n => List.foldl (updatePower (encodeValue a)) n inverseBits) initial
    _ = encodeValue (Fr.powNat a (inverseBits.foldl appendBit 0)) := fold_power a inverseBits 0
    _ = encodeValue (Fr.powNat a inverseExponent) :=
      congrArg (fun n => encodeValue (Fr.powNat a n)) inverse_exponent_bits.2.2.2
    _ = _ := congrArg encodeValue (inverse_power a).symm

end Crypto.Kzg.FrInverse
