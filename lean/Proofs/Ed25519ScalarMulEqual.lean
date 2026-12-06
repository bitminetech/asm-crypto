import Proofs.P256ModMulEqual

/-! The Ed25519 scalar multiplier uses the shared Montgomery instruction image.
The first four-limb operand may exceed the modulus. -/

open Crypto.Baseline

namespace Crypto.Ed25519.ScalarMul.ARM64.ed25519_scalar_mul

def requirements : Stateless.Requirements := (Crypto.P256.ModMul.ARM64.specificationFor false).requirements

theorem equal : Stateless.Equal requirements := Crypto.P256.ModMul.ARM64.equal_for false

end Crypto.Ed25519.ScalarMul.ARM64.ed25519_scalar_mul

namespace Crypto.Ed25519.ScalarMul.X86_64.ed25519_scalar_mul

def requirements : Stateless.Requirements := (Crypto.P256.ModMul.X86_64.specificationFor false).requirements

theorem equal : Stateless.Equal requirements := Crypto.P256.ModMul.X86_64.equal_for false

end Crypto.Ed25519.ScalarMul.X86_64.ed25519_scalar_mul

namespace Crypto.Ed25519.ScalarMul.RISCV64.ed25519_scalar_mul

def requirements : Stateless.Requirements := (Crypto.P256.ModMul.RISCV64.sailTransferFor false).specification.requirements

theorem equal : Stateless.Equal requirements := Crypto.P256.ModMul.RISCV64.equal_for false

end Crypto.Ed25519.ScalarMul.RISCV64.ed25519_scalar_mul
