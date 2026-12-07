import Proofs.BlsG2Affine.SailClaimAudit
import Proofs.BlsPsi2.RISCVEqual

namespace Crypto.BlsPsi2.SailClaimAudit

open Lean Elab Command

def check (name : Name) : CommandElabM Unit := do
  Crypto.BlsG2Affine.SailClaimAudit.check name
  liftTermElabM do
    let .thmInfo theoremInfo ← getConstInfo ``Crypto.BlsPsi2.RISCV64.retire_full
      | throwError "Missing complete psi2 retirement theorem"
    for child in #[``Crypto.BlsPsi2.RISCV64.retire_affine, ``Crypto.BlsPsi2.RISCV64.scale_retire,
        ``Crypto.BlsPsi2.RISCV64.neg_retire] do
      unless (theoremInfo.value.find? (·.isConstOf child)).isSome do
        throwError "The complete psi2 Sail retirement does not use {child}"

end Crypto.BlsPsi2.SailClaimAudit
