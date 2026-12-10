import Reference.Ed25519Freeze

namespace Crypto.Ed25519.Freeze

open EthLib.Base.ByteOrder (ofLE toLE)
open Crypto.X25519.Add (FieldElement modulus)

/-- The prime p from RFC 8032 §5.1. The pinned RFC text has SHA-256
ed63657ff389301282b169b0abde9b5dd2c7e4d524fdfa5da6ff3094fc93c4c3. -/
def rfcPrime : Nat := 2 ^ 255 - 19

/-- Canonical little-endian representative for every 256-bit input, specialized
from the RFC 8032 field modulus and the EthLib byte codec. -/
def rfcFreeze (input : FieldElement) : FieldElement :=
  toLE 32 (ofLE input % rfcPrime)

theorem modulus_eq_rfc : modulus = rfcPrime := rfl

theorem rfcFreeze_value (input : FieldElement) :
    ofLE (rfcFreeze input) = reference input := by
  rw [rfcFreeze, EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt]
  · rfl
  · exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < rfcPrime)) (by decide : rfcPrime < 256 ^ 32)

theorem rfcFreeze_canonical (input : FieldElement) : Canonical input (rfcFreeze input) :=
  rfcFreeze_value input

end Crypto.Ed25519.Freeze
