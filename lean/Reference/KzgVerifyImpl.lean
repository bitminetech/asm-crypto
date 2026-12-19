import EthLib.Cryptography.Kzg.Core
import Reference.BlsPairingCheck
import Reference.KzgFrInverse

set_option autoImplicit false

namespace Crypto.Kzg.VerifyImpl

open EthLib.Cryptography.Bls (Fp G1 G2 Fr)

/-- The initialized part of the caller's work area, together with [s]₂. -/
structure Input where
  setup : G2
  commitment : G1 Fp
  proof : G1 Fp
  z : Fr
  y : Fr

def reference (a : Input) : Bool :=
  EthLib.Cryptography.Kzg.verifyKzgProofWith a.setup a.commitment a.z a.y a.proof

def verdict (a : Input) : BitVec 64 := if reference a then 1 else 0

end Crypto.Kzg.VerifyImpl
