import Proofs.Ed25519PublicKey.ARM64QualifiedEntry
import Proofs.Ed25519PublicKey.X86QualifiedEntry
import Proofs.Ed25519PublicKey.RISCV64QualifiedEntry
import Proofs.Ed25519PublicKey.SailEd25519PublicKeyABIDecode
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let claims := #[
    ``Crypto.Ed25519.PublicKey.ARM64.Qualified.entry_decodes,
    ``Crypto.Ed25519.PublicKey.X86_64.Qualified.entry_decodes,
    ``Crypto.Ed25519.PublicKey.RISCV64.Qualified.entry_decodes,
    ``Crypto.RISCV64.SailPort.ed25519publickeyabiDecodeStartsComplete,
    ``Crypto.RISCV64.SailPort.ed25519publickeyabiDecodeAtStarts]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for claim in claims do
    let axioms ← collectAxioms claim
    let forbidden := axioms.filter fun name => !allowed.contains name
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {claim}: {forbidden}"
    logInfo m!"AXIOMS PASS {claim}: {axioms}"
