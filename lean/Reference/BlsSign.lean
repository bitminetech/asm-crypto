import Reference.BlsSecretKey
import Reference.BlsHashToG2Point
import Reference.BlsG2Compress
import Reference.BlsG2Mul
import EthLib.Cryptography.Exports.Bls

set_option autoImplicit false

namespace Crypto.BlsSign
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.BlsSecretKey (KeyBytes)

def reference (key : KeyBytes) (msg : ByteArray) : EthLib.Exports.Result ByteArray :=
  EthLib.Cryptography.Bls.Exports.signExport (packBytes key) msg

def required (msg : ByteArray) : Nat := 8192 + msg.size

def status (key : KeyBytes) (msg : ByteArray) (capacity : Nat) : BitVec 64 :=
  if (BlsSecretKey.reference key).isSome then
    if capacity < required msg then 1 else BlsHashToG2Point.status msg DST
  else 4

end Crypto.BlsSign
