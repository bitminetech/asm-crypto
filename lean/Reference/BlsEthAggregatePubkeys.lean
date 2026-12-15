import Reference.BlsAggregateKeys
import Reference.BlsG1Compress

namespace Crypto.BlsEthAggregatePubkeys

open EthLib.Cryptography.Bls (BLSPubkey BlsError)
open EthLib.Cryptography.Bls.Signatures (ethAggregatePubkeys)
open Crypto.BlsAggregateKeys (Keys)

def reference (keys : Keys) : Except BlsError BLSPubkey := ethAggregatePubkeys keys.toArray

def status (keys : Keys) : BitVec 64 :=
  match reference keys with
  | .ok _ => 0
  | .error .emptyPubkeyList => 9
  | .error _ => 5

end Crypto.BlsEthAggregatePubkeys
