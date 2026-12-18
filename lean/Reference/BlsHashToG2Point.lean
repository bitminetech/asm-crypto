import Reference.BlsClearCofactor
import Reference.BlsFpFromBytes64
import Reference.BlsSimpleSwu
import Reference.BlsIsoMapG2
import Reference.BlsXmd

set_option autoImplicit false

namespace Crypto.BlsHashToG2Point
open EthLib.Cryptography.Bls (G1 G2 BlsError)

def reference (message dst : ByteArray) : Except BlsError G2 :=
  EthLib.Cryptography.Bls.HashToCurve.hashToG2 message dst

def status (message dst : ByteArray) : BitVec 64 :=
  if (reference message dst).toOption.isSome then 0 else 10

/-- The private point result is Jacobian. Compare points independently of the output scale. -/
def represents (message dst : ByteArray) (out : G2) : Prop :=
  ∃ p, reference message dst = .ok p ∧ G1.projectiveEq out p = true

end Crypto.BlsHashToG2Point
