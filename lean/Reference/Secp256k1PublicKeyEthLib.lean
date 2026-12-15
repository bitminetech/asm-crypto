import EthLib.Cryptography.Secp256k1.Encoding

namespace Crypto.Secp256k1.PublicKey

open EthLib.Cryptography.Secp256k1 (Fn Point)

def ethlibDerive (scalar : Nat) : Option ByteArray :=
  if h : 0 < scalar ∧ scalar < Fn.modulus then
    some ((Point.mul ⟨scalar, h.2⟩ Point.generator).encodeCompressed)
  else none

def ethlibReference (privateKey : Vector UInt8 32) : Option ByteArray :=
  ethlibDerive (EthLib.Base.ByteOrder.ofBE privateKey.toList)

end Crypto.Secp256k1.PublicKey
