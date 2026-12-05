import Proofs.KzgFrPow.Exponent
import Proofs.KzgFrInverse.Literals

set_option autoImplicit false

namespace Crypto.Kzg.FrPow

/-- A four-limb public exponent and the bit semantics used by the linked scanners. -/
structure ExponentWords where
  value : Nat
  word : Nat → BitVec 64
  bit_correct : ∀ i < 256, (word (i / 64)).getLsbD (i % 64) = value.testBit i

def ExponentWords.ofNat (value : Nat) : ExponentWords where
  value := value
  word := limb value
  bit_correct := fun i _ => limb_bit value i

def inverseWords : ExponentWords where
  value := FrInverse.inverseExponent
  word := FrInverse.exponentWord
  bit_correct := FrInverse.exponent_bit

end Crypto.Kzg.FrPow
