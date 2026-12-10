import Proofs.BlsG1DoubleCanonicalEqual
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd Crypto.SailClaimAudit.check ``Crypto.BlsG1Double.Standard.RISCV64.Ambient.bls_g1_double.equal
