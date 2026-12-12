import Proofs.Ed25519PublicKey.AllEqual

open Crypto.Baseline Crypto.Ed25519.PublicKey

example (profile : Crypto.Ed25519.Expand.ARM64.LinkProfile) :
    Stateless.Equal (ARM64.Qualified.crypto_ed25519_public_key.requirements profile) :=
  ARM64.Qualified.crypto_ed25519_public_key.equal profile

example (profile : Crypto.Ed25519.Expand.X86_64.LinkProfile) :
    Stateless.Equal (X86_64.Qualified.crypto_ed25519_public_key.requirements profile) :=
  X86_64.Qualified.crypto_ed25519_public_key.equal profile

example : Stateless.Equal RISCV64.Qualified.crypto_ed25519_public_key.requirements :=
  RISCV64.Qualified.crypto_ed25519_public_key.equal
