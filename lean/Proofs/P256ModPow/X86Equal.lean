import Proofs.Secp256k1ModPow.X86Equal

namespace Crypto.P256.ModPow.X86_64.p256_mod_pow

open Crypto.Baseline Crypto.Secp256k1.ModPow.X86_64

/-- Both curves link identical instructions and multiplier displacements.
    The modulus, Montgomery constants, base and exponent come from the call.
    The common execution proof already uses P256.ModPow.referenceBytes. -/
def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  equal_of_extent

end Crypto.P256.ModPow.X86_64.p256_mod_pow
