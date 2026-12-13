import Proofs.ChaCha20AeadEncrypt
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.AeadEncrypt.ARM64.chacha20_aead_encrypt.equal,
    ``Crypto.AeadEncrypt.X86_64.chacha20_aead_encrypt.equal,
    ``Crypto.AeadEncrypt.RISCV64.chacha20_aead_encrypt.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun dependency => !allowed.contains dependency
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
