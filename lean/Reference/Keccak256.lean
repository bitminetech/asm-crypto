import Reference.SHA256
import EthLib.Cryptography.Hash.Keccak

namespace Crypto.Reference

/-- The digest is the 32 bytes defined by EthLib for Ethereum Keccak-256.
The offset and capacity in the portable layout do not enter the hash. -/
def keccak256 (message : ByteList) : Nat × Vector UInt8 32 :=
  (0, EthLib.Cryptography.Hash.Keccak.keccak256 message.bytes)

end Crypto.Reference
