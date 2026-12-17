import Reference.BlsG2Uncompress
import EthLib.Cryptography.Exports.Bls

set_option autoImplicit false
namespace Crypto.BlsG2Decode

open Crypto.BlsG2Uncompress (Input encodePoint)
open Crypto.BlsG2Neg (Point)
open EthLib.Cryptography.Bls (G2)

def decoded (bytes : Input) : Option G2 :=
  (G2.uncompress bytes).toOption.filter G2.inSubgroup

def reference (bytes : Input) : Option Point :=
  (decoded bytes).map encodePoint

def status (bytes : Input) : BitVec 64 :=
  if (reference bytes).isSome then 0 else 10

end Crypto.BlsG2Decode
