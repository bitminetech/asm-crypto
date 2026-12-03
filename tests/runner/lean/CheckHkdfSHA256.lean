import Proofs.HKDFSHA256
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.HKDFSHA256.ARM64.hkdf_extract.equal,
    ``Crypto.HKDFSHA256.ARM64.hkdf_expand.equal,
    ``Crypto.HKDFSHA256.X86_64.hkdf_extract.equal,
    ``Crypto.HKDFSHA256.X86_64.hkdf_expand.equal,
    ``Crypto.HKDFSHA256.RISCV64.hkdf_extract.equal,
    ``Crypto.HKDFSHA256.RISCV64.hkdf_expand.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun dependency => !allowed.contains dependency
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 2
