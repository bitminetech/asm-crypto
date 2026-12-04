import Proofs.P256ModMul.ARMEqual
import Proofs.P256ModMul.X86Equal
import Proofs.P256ModMul.RISCVEqual

/-! The linked secp256k1 leaves have the same instruction bytes and caller
layout as the P-256 leaves. Both take the modulus and its inverse as input.
The artifact checker binds each symbol independently. -/

namespace Crypto.Secp256k1.ModMul.ARM64.secp256k1_mod_mul
def requirements := Crypto.P256.ModMul.ARM64.p256_mod_mul.requirements
theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.P256.ModMul.ARM64.p256_mod_mul.equal
end Crypto.Secp256k1.ModMul.ARM64.secp256k1_mod_mul

namespace Crypto.Secp256k1.ModMul.X86_64.secp256k1_mod_mul
def requirements := Crypto.P256.ModMul.X86_64.p256_mod_mul.requirements
theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.P256.ModMul.X86_64.p256_mod_mul.equal
end Crypto.Secp256k1.ModMul.X86_64.secp256k1_mod_mul

namespace Crypto.Secp256k1.ModMul.RISCV64.secp256k1_mod_mul
def requirements := Crypto.P256.ModMul.RISCV64.p256_mod_mul.requirements
theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.P256.ModMul.RISCV64.p256_mod_mul.equal
end Crypto.Secp256k1.ModMul.RISCV64.secp256k1_mod_mul
