import Proofs.BlsFp2SignBitEqual
import Lean.Util.CollectAxioms
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd do
  let names := #[
    ``Crypto.BlsFp2SignBit.ARM64.bls_fp2_sign_bit.equal,
    ``Crypto.BlsFp2SignBit.X86_64.bls_fp2_sign_bit.equal,
    ``Crypto.BlsFp2SignBit.RISCV64.bls_fp2_sign_bit.equal]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun axiomName => !allowed.contains axiomName
    unless forbidden.isEmpty do
      throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: {axioms}"
  Crypto.SailClaimAudit.checkRegistered names 1
