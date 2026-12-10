import Proofs.Ed25519ScalarReduce.Modulus
import Proofs.Ed25519ScalarAdd.RFCRecord

namespace Crypto.Ed25519.ScalarMul

open EthLib.Base.ByteOrder (ofLE toLE)
open Crypto.P256.ModMul (NumberBytes radix referenceBytes referenceValue)

/-- The RFC order specialization of the Montgomery primitive. This is not
itself RFC 8032 signing: its interpretation depends on the input representation. -/
def rfcMontgomery (a b : NumberBytes) : NumberBytes :=
  toLE 32 (referenceValue Crypto.Ed25519.ScalarAdd.order (ofLE a) (ofLE b))

theorem generic_at_order (a b : NumberBytes) :
    referenceBytes Crypto.Ed25519.ScalarAdd.orderBytes a b = rfcMontgomery a b := by
  simp [referenceBytes, rfcMontgomery, Crypto.Ed25519.ScalarAdd.orderBytes_value]

theorem rfcMontgomery_value (a b : NumberBytes) :
    ofLE (rfcMontgomery a b) = referenceValue Crypto.Ed25519.ScalarAdd.order (ofLE a) (ofLE b) := by
  rw [rfcMontgomery, EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt]
  have h := Crypto.Ed25519.ScalarReduce.montgomeryBound (ofLE a) (ofLE b)
  have bound : Crypto.Ed25519.ScalarReduce.order < 256 ^ 32 := by decide +kernel
  exact h.trans bound

theorem rfcMontgomery_reduced (a b : NumberBytes) :
    ofLE (rfcMontgomery a b) < Crypto.Ed25519.ScalarAdd.order := by
  rw [rfcMontgomery_value]
  exact Crypto.Ed25519.ScalarReduce.montgomeryBound _ _

end Crypto.Ed25519.ScalarMul
