import Reference.X25519AddField
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.Ed25519.Add

open EthLib.Base.ByteOrder (ofLE toLE)
open Crypto.X25519.Add (FieldElement foldCarry wordBound)

/-- RFC 8032 section 5.1 prime; pinned RFC text SHA-256
ed63657ff389301282b169b0abde9b5dd2c7e4d524fdfa5da6ff3094fc93c4c3. -/
def rfcPrime : Nat := 2 ^ 255 - 19

def rfcSum (a b : FieldElement) : Nat := (ofLE a + ofLE b) % rfcPrime

def reference (a b : FieldElement) : FieldElement :=
  toLE 32 (foldCarry (foldCarry (ofLE a + ofLE b)))

theorem reference_value (a b : FieldElement) :
    ofLE (reference a b) = foldCarry (foldCarry (ofLE a + ofLE b)) := by
  rw [reference, EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt]
  have bounded := (Crypto.X25519.Add.folded_sum_reference a b).1
  simpa [wordBound] using bounded

theorem reference_rfc (a b : FieldElement) :
    ofLE (reference a b) % rfcPrime = rfcSum a b := by
  rw [reference_value]
  exact (Crypto.X25519.Add.folded_sum_reference a b).2

end Crypto.Ed25519.Add
