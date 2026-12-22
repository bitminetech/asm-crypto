import Proofs.Secp256k1ModMul

/- Both linked leaves use the same instructions, 104-byte modulus layout
   and P-256 reference. Each archive is checked independently. -/

namespace Crypto.P256.ModMul.ARM64.Standard.p256_mod_mul

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Crypto.Secp256k1.ModMul.ARM64.secp256k1_mod_mul.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.Secp256k1.ModMul.ARM64.secp256k1_mod_mul.equal

end Crypto.P256.ModMul.ARM64.Standard.p256_mod_mul

namespace Crypto.P256.ModMul.X86_64.Standard.p256_mod_mul

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Crypto.Secp256k1.ModMul.X86_64.secp256k1_mod_mul.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.Secp256k1.ModMul.X86_64.secp256k1_mod_mul.equal

end Crypto.P256.ModMul.X86_64.Standard.p256_mod_mul

namespace Crypto.P256.ModMul.RISCV64.Standard.p256_mod_mul

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Crypto.Secp256k1.ModMul.RISCV64.secp256k1_mod_mul.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.Secp256k1.ModMul.RISCV64.secp256k1_mod_mul.equal

end Crypto.P256.ModMul.RISCV64.Standard.p256_mod_mul
