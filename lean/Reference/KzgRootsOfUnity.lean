import EthLib.Cryptography.Kzg.Polynomials
import Reference.KzgFrInverse

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity

open Crypto.Kzg.FrSub (ScalarBytes)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computeRootsOfUnity)
open EthLib.Cryptography.Kzg.Constants (BLS_MODULUS PRIMITIVE_ROOT_OF_UNITY)

/-- The caller supplies a power-of-two order between 2 and 2^32. -/
def ValidOrder (order : Nat) : Prop :=
  ∃ log, 1 ≤ log ∧ log ≤ 32 ∧ order = 2 ^ log

def exponent (order : Nat) : Nat := (BLS_MODULUS - 1) / order

def generator : Fr := Fr.ofNat PRIMITIVE_ROOT_OF_UNITY

def root (order : Nat) : Fr := Fr.powNat generator (exponent order)

/-- The upstream natural-order roots, serialized into the assembly's Montgomery layout. -/
def reference (order : Nat) : Array ScalarBytes :=
  (computeRootsOfUnity order).map FrInverse.encode

end Crypto.Kzg.RootsOfUnity
