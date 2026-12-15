import Reference.KzgBatchInverse
import Proofs.KzgFrInverse.Scalar

namespace Crypto.Kzg.BatchInverse
open Crypto.Kzg.FrInverse
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrMul (referenceValue)
open EthLib.Cryptography.Bls (Fr)

theorem canonical_input (xs : List Nat) (valid : ∀ x ∈ xs, x < modulus) :
    (xs.map decodeValue).map encodeValue = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,encode_decodeValue x (valid x List.mem_cons_self),
      ih (fun y hy => valid y (List.mem_cons_of_mem _ hy))]

theorem encode_zero : encodeValue (0 : Fr) = 0 := by simp [encodeValue]

theorem zero_test (x : Fr) : encodeValue x = 0 ↔ x.isZero = true := by
  rw [Fr.isZero_iff]
  constructor
  · intro h
    exact (decode_encodeValue x).symm.trans ((congrArg decodeValue (h.trans encode_zero.symm)).trans (decode_encodeValue _))
  · intro h;rw [h,encode_zero]

theorem inverse_result (x : Fr) :
    encodeValue (Fr.inverse (decodeValue (encodeValue x))) = encodeValue x.inverse := by
  rw [decode_encodeValue]

/-- The two loops meet at the single inversion. On returning through a
    suffix, the second component is the accumulator for its predecessor. -/
abbrev suffix (pre : Fr) (xs : List Fr) := Fr.batchInverseAux pre xs

theorem empty (pre : Fr) : suffix pre [] = ([],pre.inverse) := rfl

theorem skip (pre x : Fr) (xs : List Fr) (zero : encodeValue x = 0) :
    suffix pre (x :: xs) = (0 :: (suffix pre xs).1,(suffix pre xs).2) := by
  unfold suffix
  rw [Fr.batchInverseAux,if_pos ((zero_test x).mp zero)]
  rfl

theorem multiply (pre x : Fr) (xs : List Fr) (nonzero : encodeValue x ≠ 0) :
    suffix pre (x :: xs) =
      (pre * (suffix (pre * x) xs).2 :: (suffix (pre * x) xs).1,(suffix (pre * x) xs).2 * x) := by
  unfold suffix
  rw [Fr.batchInverseAux,if_neg (mt (zero_test x).mpr nonzero)]

theorem suffix_length (pre : Fr) (xs : List Fr) : (suffix pre xs).1.length = xs.length := by
  induction xs generalizing pre with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : encodeValue x = 0
    · rw [skip _ _ _ h,List.length_cons,List.length_cons,ih]
    · rw [multiply _ _ _ h,List.length_cons,List.length_cons,ih]

theorem start (xs : List Fr) :
    reference (xs.map encodeValue) = (suffix Fr.one xs).1.map encodeValue := by
  simp [reference,Fr.batchInverse,suffix,List.map_map,Function.comp_def,decode_encodeValue]

theorem reference_length (xs : List Nat) : (reference xs).length = xs.length := by
  simp only [reference,Fr.batchInverse,List.length_map,List.toList_toArray]
  exact (suffix_length Fr.one (xs.map decodeValue)).trans (List.length_map _)

end Crypto.Kzg.BatchInverse
