import Reference.BlsHashToG2Point
import Reference.BlsG2Affine
import EthLib.Cryptography.Exports.Bls

set_option autoImplicit false

namespace Crypto.BlsHashToG2
open EthLib.Cryptography.Bls (G2 Fp2)

def reference (msg dst : ByteArray) : EthLib.Exports.Result ByteArray :=
  EthLib.Cryptography.Bls.Exports.hashToG2Export msg dst

def encode (xy : Fp2 × Fp2) : ByteArray :=
  xy.1.c0.toBytesBE ++ xy.1.c1.toBytesBE ++ xy.2.c0.toBytesBE ++ xy.2.c1.toBytesBE

def required (msg dst : ByteArray) : Nat := 4096 + msg.size + dst.size

def status (msg dst : ByteArray) (capacity : Nat) : BitVec 64 :=
  if capacity < required msg dst then 1 else
    match BlsHashToG2Point.reference msg dst with
    | .error _ => 10
    | .ok p => if p.isInfinity then 12 else 0

end Crypto.BlsHashToG2
