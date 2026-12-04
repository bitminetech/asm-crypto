import Proofs.X25519AddEqual

/-! The Ed25519 field addition leaf uses the same code and field contract.
The Ed25519 artifact check binds its own local symbol to that checked image. -/

namespace Crypto.Ed25519.Field.ARM64.ed25519_fe_add

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Crypto.X25519.Add.ARM64.x25519_add.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.X25519.Add.ARM64.x25519_add.equal

end Crypto.Ed25519.Field.ARM64.ed25519_fe_add

namespace Crypto.Ed25519.Field.X86_64.ed25519_fe_add

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Crypto.X25519.Add.X86_64.x25519_add.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.X25519.Add.X86_64.x25519_add.equal

end Crypto.Ed25519.Field.X86_64.ed25519_fe_add

namespace Crypto.Ed25519.Field.RISCV64.ed25519_fe_add

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Crypto.X25519.Add.RISCV64.x25519_add.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Crypto.X25519.Add.RISCV64.x25519_add.equal

end Crypto.Ed25519.Field.RISCV64.ed25519_fe_add
