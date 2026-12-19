import Proofs.Secp256k1ModPow.RISCVEqual

namespace Crypto.P256.ModPow.RISCV64.p256_mod_pow

open Crypto.Baseline Crypto.Secp256k1.ModPow.RISCV64

/-- Both curves link identical instructions and multiplier displacements.
    The modulus, Montgomery constants, base and exponent come from the call.
    The common execution proof already uses P256.ModPow.referenceBytes. -/
def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal complete paired (fun _ _ => 1) (fun timed => timed.1)

end Crypto.P256.ModPow.RISCV64.p256_mod_pow
