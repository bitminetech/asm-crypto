import Proofs.BlsG2Affine.SailClaimAudit
import Proofs.BlsPsi2.RISCVEqual

namespace Crypto.BlsPsi2.SailClaimAudit

open Lean Elab Command

def check (name : Name) : CommandElabM Unit := do
  Crypto.BlsG2Affine.SailClaimAudit.check name
  liftTermElabM do
    let .thmInfo theoremInfo ← getConstInfo ``Crypto.BlsPsi2.RISCV64.Native.retire
      | throwError "Missing complete psi2 retirement theorem"
    for child in #[``Crypto.BlsG2Affine.RISCV64.Ambient.scheduled_full,
        ``Crypto.BlsPsi2.RISCV64.segment_actual] do
      unless (theoremInfo.value.find? (·.isConstOf child)).isSome do
        throwError "The complete psi2 Sail retirement does not use {child}"

end Crypto.BlsPsi2.SailClaimAudit
