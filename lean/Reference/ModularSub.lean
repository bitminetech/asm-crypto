import EthLib.Base.ByteOrder

namespace Crypto.P256.ModSub

open EthLib.Base.ByteOrder (ofLE toLE)

/-- The canonical difference of reduced little-endian operands modulo the caller's modulus. -/
def referenceDifference (left right modulus : Vector UInt8 32) : Vector UInt8 32 :=
  toLE 32 ((ofLE left + ofLE modulus - ofLE right) % ofLE modulus)

end Crypto.P256.ModSub
