import Proofs.BlsG1AddCanonicalEqual
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd Crypto.SailClaimAudit.check ``Crypto.BlsG1Add.Standard.RISCV64.Ambient.bls_g1_add.equal
