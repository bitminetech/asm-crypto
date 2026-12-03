import Proofs.ChaCha20
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.ChaCha20.ARM64.chacha20_block.equal,
    ``Crypto.ChaCha20.ARM64.chacha20_xor.equal,
    ``Crypto.ChaCha20.X86_64.chacha20_block.equal,
    ``Crypto.ChaCha20.X86_64.chacha20_xor.equal,
    ``Crypto.ChaCha20.RISCV64.chacha20_block.equal,
    ``Crypto.ChaCha20.RISCV64.chacha20_xor.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun dependency => !allowed.contains dependency
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 2

/--
error: Crypto.ChaCha20.RISCV64.chacha20_block.symbolicEqual: referenceAndSafety must conclude Sail execution (1 required, 0 found)
-/
#guard_msgs in
run_cmd Crypto.SailClaimAudit.check ``Crypto.ChaCha20.RISCV64.chacha20_block.symbolicEqual
