import Proofs.BlsCoreVerify.SailClaimAudit

namespace Crypto.BlsFastAggregateVerifyCached.SailClaimAudit

/-- The cached fast aggregate verifier and core verifier use the same continuous Sail schedule. -/
def check := Crypto.BlsCoreVerify.SailClaimAudit.check

end Crypto.BlsFastAggregateVerifyCached.SailClaimAudit
