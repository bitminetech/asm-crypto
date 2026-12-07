import Proofs.Ed25519PublicKey.RISCV64ReboundEqual

namespace Crypto.Ed25519.PublicKey.RISCV64.ed25519_public_key

abbrev requirements : Crypto.Baseline.Stateless.Requirements := Rebound.ed25519_public_key.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Rebound.ed25519_public_key.equal

end Crypto.Ed25519.PublicKey.RISCV64.ed25519_public_key
