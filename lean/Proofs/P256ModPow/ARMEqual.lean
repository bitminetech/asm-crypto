import Proofs.Secp256k1ModPow.ARMFPCR

namespace Crypto.P256.ModPow.ARM64.p256_mod_pow

open Crypto.Baseline Crypto.Secp256k1.ModPow.ARM64

/-- Both curves link identical instructions and multiplier displacements.
    The modulus, Montgomery constants, base and exponent come from the call.
    The common execution proof already uses P256.ModPow.referenceBytes. -/
def requirements : Stateless.Requirements := secp256k1_mod_pow.framed.requirements

theorem equal : Stateless.Equal requirements :=
  secp256k1_mod_pow.equal

end Crypto.P256.ModPow.ARM64.p256_mod_pow
