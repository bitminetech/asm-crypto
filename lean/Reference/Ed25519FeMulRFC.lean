import Reference.X25519Mul
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Ed25519.FeMul

open EthLib.Base.ByteOrder (ofLE toLE)
open Crypto.X25519.Add (FieldElement wordBound)
open Crypto.X25519.Mul (reduceProduct)

/-- RFC 8032 section 5.1 prime; RFC text SHA-256
ed63657ff389301282b169b0abde9b5dd2c7e4d524fdfa5da6ff3094fc93c4c3. -/
def rfcPrime : Nat := 2 ^ 255 - 19

def rfcProduct (a b : FieldElement) : Nat := (ofLE a * ofLE b) % rfcPrime

/-- The exact folded, potentially noncanonical, 32-byte representative. -/
def reference (a b : FieldElement) : FieldElement :=
  toLE 32 (reduceProduct (ofLE a * ofLE b))

theorem reference_value (a b : FieldElement) :
    ofLE (reference a b) = reduceProduct (ofLE a * ofLE b) := by
  rw [reference, EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt]
  have bounded := (Crypto.X25519.Mul.reduced_product_reference a b).1
  simpa [wordBound] using bounded

theorem reference_rfc (a b : FieldElement) :
    ofLE (reference a b) % rfcPrime = rfcProduct a b := by
  rw [reference_value]
  exact (Crypto.X25519.Mul.reduced_product_reference a b).2

end Crypto.Ed25519.FeMul
