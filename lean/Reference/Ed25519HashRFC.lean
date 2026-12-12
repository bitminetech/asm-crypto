import EthLib.Cryptography.Hash.Sha512

namespace Crypto.Reference.Ed25519HashRFC

/-- RFC 8032 §5.1.6 steps 2 and 4, and §5.1.7 step 2, before scalar reduction. -/
def reference (prefixBytes message : ByteArray) : Nat × Vector UInt8 64 :=
  (0, EthLib.Cryptography.Hash.Sha512.hash64 (prefixBytes ++ message))

end Crypto.Reference.Ed25519HashRFC
