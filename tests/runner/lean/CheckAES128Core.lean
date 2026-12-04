import Proofs.AES128Core
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let functions := #[`aes128_expand, `aes128_encrypt4, `aes128_bitslice, `aes128_sbox, `aes128_mix]
  let targets := #[`Crypto.AES128CTR.ARM64, `Crypto.AES128CTR.X86_64, `Crypto.AES128CTR.RISCV64]
  let names := targets.flatMap fun target => functions.map fun f => target ++ f ++ `equal
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun dependency => !allowed.contains dependency
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names functions.size
