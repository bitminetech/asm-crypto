import Reference.BlsSecretKey

namespace Crypto.BlsSkToPk

open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls.Signatures (SecretKey skToPk)

def reference (key : Vector UInt8 32) : Option (Vector UInt8 48) :=
  (SecretKey.fromBytes (packBytes key)).toOption.map skToPk

def status (key : Vector UInt8 32) : BitVec 64 :=
  if (reference key).isSome then 0 else 4

end Crypto.BlsSkToPk
