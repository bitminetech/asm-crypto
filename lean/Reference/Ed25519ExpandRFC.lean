import EthLib.Cryptography.Hash.Sha512
import EthLib.Base.ByteOrder

namespace Crypto.Reference.Ed25519ExpandRFC

/-- RFC 8032 §5.1.5, steps 1–2, and §5.1.6's definition of the prefix. -/
def reference (seed : Vector UInt8 32) : Vector UInt8 32 × Vector UInt8 32 :=
  let digest := EthLib.Cryptography.Hash.Sha512.hash64 ⟨seed.toArray⟩
  let lower : Vector UInt8 32 := Vector.ofFn fun i => digest[i.val]!
  let noncePrefix : Vector UInt8 32 := Vector.ofFn fun i => digest[32 + i.val]!
  let scalar := 2 ^ 254 + 8 * ((EthLib.Base.ByteOrder.ofLE lower / 8) % 2 ^ 251)
  (EthLib.Base.ByteOrder.toLE 32 scalar, noncePrefix)

end Crypto.Reference.Ed25519ExpandRFC
