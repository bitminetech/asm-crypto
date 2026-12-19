import EthLib.Cryptography.Secp256k1.Ecdsa

namespace Crypto.Secp256k1.Verify

open EthLib.Cryptography.Secp256k1 (Point)
open EthLib.Cryptography.Secp256k1.Ecdsa (verify isLowS)
open EthLib.Base.ByteOrder (ofBE)

/-- A decoding failure returns status 5 with no result. Otherwise the
    signature is a public boolean outcome, including range failures. -/
def reference (key : Vector UInt8 33) (hash : Vector UInt8 32)
    (signature : Vector UInt8 64) : Option Bool :=
  match Point.decode ⟨key.toArray⟩ with
  | .error _ => none
  | .ok q =>
    let r := ofBE (signature.toList.take 32)
    let s := ofBE (signature.toList.drop 32)
    some (isLowS s && verify q hash r s)

end Crypto.Secp256k1.Verify
