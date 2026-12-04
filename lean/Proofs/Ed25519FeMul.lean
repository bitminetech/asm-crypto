import Proofs.X25519Mul
import Reference.Ed25519FeMul

/-! The Ed25519 field multiply is checked against the same complete instruction
images as the Curve25519 field multiply, including the Sail return fetch. Each
theorem binds a separate local symbol through the linked-image checker. -/

open Crypto.Baseline

namespace Crypto.Ed25519.FeMul.ARM64.ed25519_fe_mul

def requirements : Stateless.Requirements := Crypto.X25519.Mul.ARM64.x25519_mul.requirements

theorem equal : Stateless.Equal requirements := Crypto.X25519.Mul.ARM64.x25519_mul.equal

end Crypto.Ed25519.FeMul.ARM64.ed25519_fe_mul

namespace Crypto.Ed25519.FeMul.X86_64.ed25519_fe_mul

def requirements : Stateless.Requirements := Crypto.X25519.Mul.X86_64.x25519_mul.requirements

theorem equal : Stateless.Equal requirements := Crypto.X25519.Mul.X86_64.x25519_mul.equal

end Crypto.Ed25519.FeMul.X86_64.ed25519_fe_mul

namespace Crypto.Ed25519.FeMul.RISCV64.ed25519_fe_mul

def requirements : Stateless.Requirements := Crypto.X25519.Mul.RISCV64.x25519_mul.requirements

theorem equal : Stateless.Equal requirements := Crypto.X25519.Mul.RISCV64.x25519_mul.equal

end Crypto.Ed25519.FeMul.RISCV64.ed25519_fe_mul
