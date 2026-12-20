import Reference.BlsFastAggregateVerify
import Reference.BlsKeyCacheFill

namespace Crypto.BlsFastAggregateVerifyCached

open Crypto.BlsKeyCacheFill (Entry fill)
open Crypto.BlsG2Uncompress (Input)
open EthLib.Cryptography.Bls (BLSPubkey G1)

abbrev KeyTable := Nat → BLSPubkey
abbrev Cache := Nat → Entry

/-- Repeated indices select the same key repeatedly, in the order supplied. -/
def reference (keys : KeyTable) (indices : List Nat) (count : Nat) (msg : ByteArray) (sig : Input) : Bool :=
  if indices.all (fun i => decide (i < count)) then
    EthLib.Cryptography.Bls.Signatures.fastAggregateVerify (indices.map keys).toArray msg sig
  else false

def result (keys : KeyTable) (indices : List Nat) (count : Nat) (msg : ByteArray) (sig : Input)
    (capacity : Nat) (before : BitVec 64) : BitVec 64 :=
  if capacity < BlsFastAggregateVerify.required msg then before
  else if reference keys indices count msg sig then 1 else 0

def updated (keys : KeyTable) (old : Cache) (i : Nat) : Cache :=
  fun j => if j = i then fill (keys i) (old i) else old j

/-- Stop before an out-of-range access, or after recording the first rejected key. -/
def visit (keys : KeyTable) (count : Nat) : List Nat → Cache → Cache
  | [], old => old
  | i :: tail, old =>
    if i < count then
      match G1.keyValidatePoint (keys i) with
      | .error _ => updated keys old i
      | .ok _ => visit keys count tail (updated keys old i)
    else old

def finalCache (keys : KeyTable) (indices : List Nat) (count : Nat) (msg : ByteArray)
    (capacity : Nat) (old : Cache) : Cache :=
  if capacity < BlsFastAggregateVerify.required msg then old else visit keys count indices old

end Crypto.BlsFastAggregateVerifyCached
