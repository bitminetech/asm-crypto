import Reference.BlsFastVerify

namespace Crypto.BlsEthFastAggregateVerify

open Crypto.BlsAggregateKeys (Keys)
open Crypto.BlsG2Uncompress (Input)

def reference (pk : Keys) (msg : ByteArray) (sig : Input) : Bool :=
  EthLib.Cryptography.Bls.Signatures.ethFastAggregateVerify pk.toArray msg sig

def required (msg : ByteArray) := 8192 + msg.size

def status (msg : ByteArray) (capacity : Nat) : BitVec 64 :=
  if capacity < required msg then 1 else 0

def result (pk : Keys) (msg : ByteArray) (sig : Input) (capacity : Nat) (before : BitVec 64) : BitVec 64 :=
  if capacity < required msg then before else if reference pk msg sig then 1 else 0

end Crypto.BlsEthFastAggregateVerify
