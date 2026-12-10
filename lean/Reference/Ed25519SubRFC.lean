import Reference.Curve25519Sub

namespace Crypto.Ed25519.Sub

open EthLib.Base.ByteOrder (ofLE toLE)
open Crypto.Reference.Curve25519Sub (FieldElement foldedDifference wordBound)

/-- RFC 8032 section 5.1 prime. The pinned RFC text has SHA-256
ed63657ff389301282b169b0abde9b5dd2c7e4d524fdfa5da6ff3094fc93c4c3. -/
def rfcPrime : Nat := 2 ^ 255 - 19

/-- Field subtraction for unrestricted 256-bit EthLib little-endian inputs. -/
def rfcDifference (a b : FieldElement) : Nat :=
  (ofLE a + rfcPrime - ofLE b % rfcPrime) % rfcPrime

/-- The particular, not necessarily canonical, output chosen by the routine. -/
def reference (a b : FieldElement) : FieldElement :=
  toLE 32 (foldedDifference (ofLE a) (ofLE b))

theorem reference_value (a b : FieldElement) :
    ofLE (reference a b) = foldedDifference (ofLE a) (ofLE b) := by
  rw [reference, EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt]
  have bounded := (Crypto.Reference.Curve25519Sub.foldedDifference_reference a b).1
  simpa [wordBound] using bounded

theorem reference_rfc (a b : FieldElement) :
    ofLE (reference a b) % rfcPrime = rfcDifference a b := by
  rw [reference_value]
  exact (Crypto.Reference.Curve25519Sub.foldedDifference_reference a b).2

end Crypto.Ed25519.Sub
