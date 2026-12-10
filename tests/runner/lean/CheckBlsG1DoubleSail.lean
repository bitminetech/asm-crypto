import Proofs.BlsG1DoubleCanonicalEqual
import Proofs.SailClaimAudit

open Lean Elab Command in
run_cmd Crypto.SailClaimAudit.check ``Crypto.BlsG1Double.Standard.RISCV64.bls_g1_double_standard.equal
