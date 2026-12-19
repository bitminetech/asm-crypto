import Proofs.Secp256k1Sign.ARMTrace
import Proofs.Secp256k1Sign.X86Select
import Proofs.Secp256k1Sign.RISCVNonce
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ARM64.decoded_operand,
    ``Crypto.Secp256k1.Sign.X86_64.decoded_operand,
    ``Crypto.Secp256k1.Sign.RISCV64.decoded_operand,
    ``Crypto.Secp256k1.Sign.ARM64.gate_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.test_scalar,
    ``Crypto.Secp256k1.Sign.ARM64.gate_public,
    ``Crypto.Secp256k1.Sign.ARM64.nonce_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.nonce_effect,
    ``Crypto.Secp256k1.Sign.ARM64.nonce_public,
    ``Crypto.Secp256k1.Sign.X86_64.gate_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.test_scalar,
    ``Crypto.Secp256k1.Sign.X86_64.gate_public,
    ``Crypto.Secp256k1.Sign.X86_64.nonce_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.nonce_effect,
    ``Crypto.Secp256k1.Sign.X86_64.nonce_public,
    ``Crypto.Secp256k1.Sign.RISCV64.gate_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.test_scalar,
    ``Crypto.Secp256k1.Sign.RISCV64.gate_public,
    ``Crypto.Secp256k1.Sign.RISCV64.nonce_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.nonce_effect,
    ``Crypto.Secp256k1.Sign.RISCV64.nonce_public,
    ``Crypto.Secp256k1.Sign.RISCV64.gate_grants,
    ``Crypto.Secp256k1.Sign.RISCV64.nonce_grants,
    ``Crypto.Secp256k1.Sign.X86_64.gate_outcome_public]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
