import EthLib.Cryptography.Proofs.Bls.Fr
import Reference.KzgFrMul

namespace Crypto.Kzg.FrInverse

open Crypto.Kzg.FrSub (ScalarBytes modulus)
open Crypto.Kzg.FrMul (radixInverse)
open EthLib.Base.ByteOrder (ofLE toLE)
open EthLib.Cryptography.Bls (Fr)

def radix : Nat := 2 ^ 256

/-- Convert a raw little-endian Montgomery residue to the pinned EthLib scalar field. -/
def decodeValue (word : Nat) : Fr := Fr.ofNat (word * radixInverse % modulus)

def encodeValue (a : Fr) : Nat := a.val * radix % modulus

def decode (input : ScalarBytes) : Fr := decodeValue (ofLE input)

def encode (a : Fr) : ScalarBytes := toLE 32 (encodeValue a)

def inverseExponent : Nat := modulus - 2

/-- The inverse retains EthLib's zero case and the assembly's Montgomery byte layout. -/
def referenceBytes (input : ScalarBytes) : ScalarBytes := encode (Fr.inverse (decode input))

/-- A public exponent uses the same field conversion as inversion. -/
def referencePower (base exponent : ScalarBytes) : ScalarBytes := encode (Fr.powNat (decode base) (ofLE exponent))

theorem modulus_agrees : Fr.modulus = modulus := rfl

theorem radix_inverse : radix * radixInverse % modulus = 1 := by decide +kernel

theorem inverse_power (a : Fr) : Fr.inverse a = Fr.powNat a inverseExponent := by
  apply EthLib.Cryptography.Montgomery.toZMod_injective
  rw [Fr.toZMod_powNat]
  change EthLib.Cryptography.Montgomery.toZMod (EthLib.Cryptography.Montgomery.powLimbs a Fr.params.pm2) = _
  rw [EthLib.Cryptography.Montgomery.toZMod_powLimbs, Fr.params.pm2_spec]
  rfl

end Crypto.Kzg.FrInverse
