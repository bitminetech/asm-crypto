import EthLib.Cryptography.Bls.Signatures

set_option autoImplicit false
namespace Crypto.BlsAggregate

open EthLib.Cryptography.Bls (BLSSignature BlsError)

abbrev Signatures := List BLSSignature
abbrev Result := Except BlsError BLSSignature

/-- The core ABI takes an ordered list of compressed signatures. -/
def reference (entries : Signatures) : Result :=
  EthLib.Cryptography.Bls.Signatures.aggregate entries.toArray

def status (entries : Signatures) : BitVec 64 :=
  if entries.isEmpty then 9 else if (reference entries).toOption.isSome then 0 else 8

end Crypto.BlsAggregate
