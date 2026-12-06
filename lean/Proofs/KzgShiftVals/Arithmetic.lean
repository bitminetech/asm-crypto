import Reference.KzgShiftVals
import Proofs.KzgFrInverse.Scalar

namespace Crypto.Kzg.ShiftVals

open Crypto.Kzg.FrMul (referenceValue)
open Crypto.Kzg.FrInverse (decodeValue encodeValue)
open Crypto.Kzg.FrSub (modulus)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (shiftValsAux)

/-- Exact residue recurrence implemented by the two Montgomery products per iteration. -/
def montgomeryLoop (factor : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | power, value :: more =>
    referenceValue value power :: montgomeryLoop factor (referenceValue power factor) more

theorem montgomeryLoop_eq (factor power : Fr) (values : List Fr) :
    montgomeryLoop (encodeValue factor) (encodeValue power) (values.map encodeValue) =
      (shiftValsAux factor power values).map encodeValue := by
  induction values generalizing power with
  | nil => rfl
  | cons value more ih =>
    simp only [List.map_cons, montgomeryLoop, shiftValsAux, FrInverse.encode_mul, ih]

theorem canonical_input_loop (factor : Nat) (values : List Nat) (validFactor : factor < modulus)
    (validValues : ∀ w ∈ values, w < modulus) :
    montgomeryLoop factor (encodeValue Fr.one) values =
      (shiftValsAux (decodeValue factor) Fr.one (values.map decodeValue)).map encodeValue := by
  have input : (values.map decodeValue).map encodeValue = values := by
    induction values with
    | nil => rfl
    | cons value more ih =>
      rw [List.map_cons, List.map_cons, FrInverse.encode_decodeValue value (validValues _ List.mem_cons_self)]
      exact congrArg (value :: ·) (ih fun w held => validValues w (List.mem_cons_of_mem _ held))
  have result := montgomeryLoop_eq (decodeValue factor) Fr.one (values.map decodeValue)
  rwa [FrInverse.encode_decodeValue _ validFactor, input] at result

theorem next_power (factor : Fr) (i : Nat) :
    referenceValue (encodeValue (Fr.powNat factor i)) (encodeValue factor) =
      encodeValue (Fr.powNat factor (i + 1)) := by
  rw [FrInverse.encode_mul, Fr.powNat_succ, Fr.mul_comm]

theorem auxiliary_index (factor : Fr) (values : List Fr) (start i : Nat) :
    (shiftValsAux factor (Fr.powNat factor start) values)[i]? =
      values[i]?.map (fun value => value * Fr.powNat factor (start + i)) := by
  induction values generalizing start i with
  | nil => rfl
  | cons value more ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have power : Fr.powNat factor start * factor = Fr.powNat factor (start + 1) := by
        rw [Fr.powNat_succ, Fr.mul_comm]

      have index : start + 1 + i = start + (i + 1) := by omega
      simp only [shiftValsAux, List.getElem?_cons_succ, power, ih, index]

theorem reference_index (values : Array Nat) (factor i : Nat) :
    (referenceResidues values factor)[i]? =
      values[i]?.map (fun value => encodeValue (decodeValue value * Fr.powNat (decodeValue factor) i)) := by
  have relation := auxiliary_index (decodeValue factor) (values.map decodeValue).toList 0 i
  rw [Fr.powNat_zero, Nat.zero_add, Array.toList_map] at relation
  simp only [referenceResidues, EthLib.Cryptography.Kzg.shiftVals, Array.getElem?_map,
    List.getElem?_toArray, Array.toList_map, relation, List.getElem?_map, Option.map_map,
    Function.comp_def]
  have lookup : values.toList[i]? = values[i]? := by
    cases values
    exact List.getElem?_toArray.symm
  rw [lookup]

end Crypto.Kzg.ShiftVals
