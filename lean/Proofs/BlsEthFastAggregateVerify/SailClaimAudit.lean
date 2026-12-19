import Proofs.BlsCoreVerify.SailClaimAudit

namespace Crypto.BlsEthFastAggregateVerify.SailClaimAudit

/-- The public Ethereum fast aggregate verifier and core verifier use the same continuous Sail schedule. -/
def check := Crypto.BlsCoreVerify.SailClaimAudit.check

end Crypto.BlsEthFastAggregateVerify.SailClaimAudit
