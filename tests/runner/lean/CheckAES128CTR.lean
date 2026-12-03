import Proofs.AES128CTR
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.AES128CTR.ARM64.aes128_ctr.equal,
    ``Crypto.AES128CTR.ARM64.aes128_ctr_xor.equal,
    ``Crypto.AES128CTR.X86_64.aes128_ctr.equal,
    ``Crypto.AES128CTR.X86_64.aes128_ctr_xor.equal,
    ``Crypto.AES128CTR.RISCV64.aes128_ctr.equal,
    ``Crypto.AES128CTR.RISCV64.aes128_ctr_xor.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun dependency => !allowed.contains dependency
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 2
