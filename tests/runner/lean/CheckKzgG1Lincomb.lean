import Proofs.KzgG1Lincomb.ARMFPCR
import Proofs.KzgG1LincombEqual
import Proofs.SailClaimAudit
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let roots := #[
    ``Crypto.Kzg.G1Lincomb.ARM64.kzg_g1_lincomb.equal,
    ``Crypto.Kzg.G1Lincomb.RISCV64.kzg_g1_lincomb.equal,
    ``Crypto.Kzg.G1Lincomb.X86_64.kzg_g1_lincomb.equal
  ]
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in roots do
    let axioms ← collectAxioms name
    let forbidden := axioms.filter fun n => !allowed.contains n
    unless forbidden.isEmpty do throwError "Forbidden axioms in {name}: {forbidden}"
    logInfo m!"AXIOMS PASS {name}: [{String.intercalate ", " (axioms.toList.map Name.toString)}]"
  Crypto.SailClaimAudit.check ``Crypto.Kzg.G1Lincomb.RISCV64.kzg_g1_lincomb.equal

open Lean Elab Command in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in #[``Crypto.Kzg.G1Lincomb.ARM64.FramedSchedule.preservesFPCR,
                ``Crypto.Kzg.G1Lincomb.ARM64.referenceWithFPCR,
                ``Crypto.Kzg.G1Lincomb.ARM64.pairedWithFPCR] do
    let axioms ← collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Forbidden FPCR frame axioms in {name}: {axioms}"
    logInfo m!"FPCR FRAME PASS {name}: {axioms}"
