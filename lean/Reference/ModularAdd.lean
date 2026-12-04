import EthLib.Base.Proofs.ByteOrder

namespace Crypto.P256.ModAdd

open EthLib.Base.ByteOrder (ofLE toLE)

abbrev NumberBytes := Vector UInt8 32

/-- The canonical sum of reduced little-endian operands modulo the caller's modulus. -/
def referenceBytes (a b modulus : NumberBytes) : NumberBytes :=
  toLE 32 ((ofLE a + ofLE b) % ofLE modulus)

end Crypto.P256.ModAdd
