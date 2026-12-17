import EthLib.Cryptography.Kzg.Core

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl
open EthLib.Cryptography.Kzg (TrustedSetup Polynomial computeKzgProofImpl)
open EthLib.Cryptography.Bls (Fr)

/-- The private function returns the uncompressed projective point. The
    postcondition also checks its exact compressed proof and evaluation. -/
def reference (st : TrustedSetup) (poly : Polynomial) (z : Fr) :=
  computeKzgProofImpl st poly z

end Crypto.Kzg.ProofImpl
