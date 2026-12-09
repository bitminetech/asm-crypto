import EthLib.Cryptography.Secp256r1.Encoding
import EthLib.Base.ByteOrder

namespace Crypto.P256.PublicKey

open EthLib.Cryptography.Secp256r1 (Fn Point)
open EthLib.Base.ByteOrder (ofBE)

/-- P-256 public-key derivation against the pinned EthLib curve and SEC 1 encoder. -/
def ethlibDerive (scalar : Nat) : Option ByteArray :=
  if h : 0 < scalar ∧ scalar < Fn.modulus then
    some ((Point.mul ⟨scalar, h.2⟩ Point.generator).encodeUncompressed)
  else none

/-- Decode the assembly's 32-byte big-endian private key before derivation. -/
def ethlibReference (privateKey : Vector UInt8 32) : Option ByteArray :=
  ethlibDerive (ofBE privateKey.toList)

end Crypto.P256.PublicKey
