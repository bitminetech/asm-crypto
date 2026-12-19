import Proofs.Secp256k1ModSub

/- Both linked leaves use the same instructions, 104-byte modulus layout
   and P-256 reference. Each archive is checked independently. -/

namespace Crypto.P256.ModSub.ARM64.Standard.p256_mod_sub

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Crypto.Secp256k1.ModSub.ARM64.secp256k1_mod_sub.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.Secp256k1.ModSub.ARM64.secp256k1_mod_sub.equal

end Crypto.P256.ModSub.ARM64.Standard.p256_mod_sub

namespace Crypto.P256.ModSub.X86_64.Standard.p256_mod_sub

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Crypto.Secp256k1.ModSub.X86_64.secp256k1_mod_sub.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.Secp256k1.ModSub.X86_64.secp256k1_mod_sub.equal

end Crypto.P256.ModSub.X86_64.Standard.p256_mod_sub

namespace Crypto.P256.ModSub.RISCV64.Standard.p256_mod_sub

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Crypto.Secp256k1.ModSub.RISCV64.secp256k1_mod_sub.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.Secp256k1.ModSub.RISCV64.secp256k1_mod_sub.equal

end Crypto.P256.ModSub.RISCV64.Standard.p256_mod_sub
