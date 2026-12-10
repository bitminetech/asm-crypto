import Proofs.Ed25519FeMul.ARM64Ambient
import Proofs.Ed25519FeMul.X86Ambient
import Proofs.Ed25519FeMul.RISCV64Ambient

open Crypto.Baseline

namespace Crypto.Ed25519.FeMul.ARM64.ed25519_fe_mul

def requirements : Stateless.Requirements := Crypto.Ed25519.FeMul.ARM64.Standard.ed25519_fe_mul.requirements

theorem equal : Stateless.Equal requirements := Crypto.Ed25519.FeMul.ARM64.Standard.ed25519_fe_mul.equal

end Crypto.Ed25519.FeMul.ARM64.ed25519_fe_mul

namespace Crypto.Ed25519.FeMul.X86_64.ed25519_fe_mul

def requirements : Stateless.Requirements := Crypto.Ed25519.FeMul.X86_64.Standard.ed25519_fe_mul.requirements

theorem equal : Stateless.Equal requirements := Crypto.Ed25519.FeMul.X86_64.Standard.ed25519_fe_mul.equal

end Crypto.Ed25519.FeMul.X86_64.ed25519_fe_mul

namespace Crypto.Ed25519.FeMul.RISCV64.ed25519_fe_mul

def requirements : Stateless.Requirements := Crypto.Ed25519.FeMul.RISCV64.Standard.ed25519_fe_mul.requirements

theorem equal : Stateless.Equal requirements := Crypto.Ed25519.FeMul.RISCV64.Standard.ed25519_fe_mul.equal

end Crypto.Ed25519.FeMul.RISCV64.ed25519_fe_mul
