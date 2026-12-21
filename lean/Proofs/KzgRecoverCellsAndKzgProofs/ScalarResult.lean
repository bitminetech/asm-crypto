import Proofs.KzgFft.Arithmetic
import Proofs.KzgFft.LeafResult
import Proofs.KzgVerifyImpl.Negative
import Proofs.KzgVerifyImpl.Calls

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.Scalar

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (residue Outside)
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical decode_encodeValue encode_decodeValue)
open Crypto.Kzg.VerifyImpl (ScalarAt Negated field)
open Crypto.Kzg.Fft (LeafResult Field)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fr)

variable {m n : Arm64.Memory} {p q z : Address} {x y : Fr}

theorem read (x : Fr) : ofLE (toLE 32 (encodeValue x)) = encodeValue x := by
  rw [ofLE_toLE,Nat.mod_eq_of_lt ((encoded_canonical x).trans (by decide))]

theorem scalarAt (left : residue m p = encodeValue x) : ScalarAt m p x := by
  have eq : field m p = toLE 32 (encodeValue x) := congrArg (toLE 32) left
  constructor
  · rw [eq,Crypto.KzgFrNeg.Valid,read]
    exact encoded_canonical _
  · rw [eq,FrInverse.decode,read,decode_encodeValue]

theorem stored (r : ScalarAt m p x) : residue m p = encodeValue x := by
  have w : ofLE (field m p) = residue m p := by
    rw [field,ofLE_toLE,Nat.mod_eq_of_lt]
    · rfl
    · exact (Crypto.P256.ModAdd.ARM64.readLimbs m p).value_lt
  have e := r.decoded
  rw [FrInverse.decode,w] at e
  have bound := r.canonical
  rw [Crypto.KzgFrNeg.Valid,w] at bound
  rw [← e,encode_decodeValue _ bound]

theorem negative (h : Negated m n p z) (left : residue m p = encodeValue x) :
    residue n z = encodeValue (-x) ∧ Outside ⟨z,32⟩ m n :=
  ⟨stored ((scalarAt left).neg h.value),h.frame⟩

theorem difference (h : LeafResult FrSub.referenceBytes m n p q z)
    (left : residue m p = encodeValue x) (right : residue m q = encodeValue y) :
    residue n z = encodeValue (x-y) ∧ Outside ⟨z,32⟩ m n := by
  refine ⟨?_,h.stable⟩
  have v := h.value
  rw [left,right] at v
  have ans := v.trans (Field.answer .sub (read x) (read y))
  have eq := congrArg ofLE ans
  have dest : residue n z < 256^32 := (Crypto.P256.ModAdd.ARM64.readLimbs n z).value_lt
  rw [ofLE_toLE,Nat.mod_eq_of_lt dest,read] at eq
  exact eq

#print axioms read
#print axioms scalarAt
#print axioms stored
#print axioms negative
#print axioms difference
end Crypto.Kzg.RecoverCellsAndKzgProofs.Scalar
