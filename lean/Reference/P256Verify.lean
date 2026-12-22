import EthLib.Cryptography.Secp256r1.Encoding
import EthLib.Base.ByteOrder

namespace Crypto.P256.Verify
open EthLib.Cryptography.Secp256r1 (Point verify)
open EthLib.Base.ByteOrder (ofBE)

/-- Uncompressed SEC 1 keys and raw r,s with the full P-256 scalar range. -/
def reference (key : Vector UInt8 65) (hash : Vector UInt8 32)
    (signature : Vector UInt8 64) : Option Bool :=
  match Point.decodeUncompressed ⟨key.toArray⟩ with
  | none => none
  | some q =>
    let r := ofBE (signature.toList.take 32)
    let s := ofBE (signature.toList.drop 32)
    some (verify q (ofBE hash.toList) r s)

end Crypto.P256.Verify
