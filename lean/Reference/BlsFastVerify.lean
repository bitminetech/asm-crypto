import Reference.BlsCoreVerify
import Reference.BlsAggregateKeys
import Reference.BlsG1Compress

namespace Crypto.BlsFastVerify

open Crypto.BlsAggregateKeys (Keys)
open Crypto.BlsG2Uncompress (Input)

def reference (keys : Keys) (msg : ByteArray) (sig : Input) : Bool :=
  EthLib.Cryptography.Bls.Signatures.fastAggregateVerify keys.toArray msg sig

def verdict (keys : Keys) (msg : ByteArray) (sig : Input) : BitVec 64 :=
  if reference keys msg sig then 1 else 0

end Crypto.BlsFastVerify
