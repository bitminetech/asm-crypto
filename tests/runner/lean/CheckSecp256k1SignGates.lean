import Proofs.Secp256k1Sign.ARMPair
import Proofs.Secp256k1Sign.X86Grants
import Proofs.Secp256k1Sign.RISCVGrants
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.Secp256k1.Sign.ARM64.entry_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.closing_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.decision,
    ``Crypto.Secp256k1.Sign.ARM64.rejected_returns,
    ``Crypto.Secp256k1.Sign.ARM64.prefix_public,
    ``Crypto.Secp256k1.Sign.ARM64.rejected_pair,
    ``Crypto.Secp256k1.Sign.ARM64.entry_replay,
    ``Crypto.Secp256k1.Sign.ARM64.rejected_replay,
    ``Crypto.Secp256k1.Sign.ARM64.key_decision,
    ``Crypto.Secp256k1.Sign.ARM64.hash_bytes,
    ``Crypto.Secp256k1.Sign.ARM64.input_public,
    ``Crypto.Secp256k1.Sign.ARM64.input_operand,
    ``Crypto.Secp256k1.Sign.ARM64.draw_public,
    ``Crypto.Secp256k1.Sign.ARM64.decoded_operand,
    ``Crypto.Secp256k1.Sign.X86_64.entry_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.closing_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.decision,
    ``Crypto.Secp256k1.Sign.X86_64.rejected_returns,
    ``Crypto.Secp256k1.Sign.X86_64.prefix_public,
    ``Crypto.Secp256k1.Sign.X86_64.rejected_pair,
    ``Crypto.Secp256k1.Sign.X86_64.entry_replay,
    ``Crypto.Secp256k1.Sign.X86_64.rejected_replay,
    ``Crypto.Secp256k1.Sign.X86_64.linked_rejected_pair,
    ``Crypto.Secp256k1.Sign.X86_64.key_decision,
    ``Crypto.Secp256k1.Sign.X86_64.hash_bytes,
    ``Crypto.Secp256k1.Sign.X86_64.input_public,
    ``Crypto.Secp256k1.Sign.X86_64.input_operand,
    ``Crypto.Secp256k1.Sign.X86_64.draw_public,
    ``Crypto.Secp256k1.Sign.X86_64.decoded_operand,
    ``Crypto.Secp256k1.Sign.RISCV64.entry_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.closing_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.decision,
    ``Crypto.Secp256k1.Sign.RISCV64.rejected_returns,
    ``Crypto.Secp256k1.Sign.RISCV64.prefix_public,
    ``Crypto.Secp256k1.Sign.RISCV64.rejected_pair,
    ``Crypto.Secp256k1.Sign.RISCV64.entry_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.rejected_replay,
    ``Crypto.Secp256k1.Sign.RISCV64.linked_rejected_pair,
    ``Crypto.Secp256k1.Sign.RISCV64.key_decision,
    ``Crypto.Secp256k1.Sign.RISCV64.hash_bytes,
    ``Crypto.Secp256k1.Sign.RISCV64.input_public,
    ``Crypto.Secp256k1.Sign.RISCV64.input_operand,
    ``Crypto.Secp256k1.Sign.RISCV64.draw_public,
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
