import Reference.BlsKeyValidatePoint
import EthLib.Cryptography.Bls.Signatures

namespace Crypto.BlsAggregateKeys

open EthLib.Cryptography.Bls (BLSPubkey BlsError Fp G1)
open EthLib.Cryptography.Bls.Signatures (aggregatePubkeyPoint)

abbrev Keys := List BLSPubkey
abbrev Sum := Except BlsError (G1 Fp)

def reference (keys : Keys) : Sum := aggregatePubkeyPoint keys.toArray

def status (keys : Keys) : BitVec 64 :=
  match reference keys with
  | .ok _ => 0
  | .error .emptyPubkeyList => 9
  | .error _ => 5

end Crypto.BlsAggregateKeys
