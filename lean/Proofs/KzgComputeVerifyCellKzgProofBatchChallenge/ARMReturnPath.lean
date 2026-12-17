import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMReturn

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 27000

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
namespace ReturnSite

theorem checked (site : ReturnSite) : Crypto.Poly1305.ARM64.checkStraightLine wrapper site.offset site.code = true := by
  cases site
  · simp only [offset,code,success_bytes,finish_bytes]
    decide +kernel
  · exact fragments.finishOK
  · exact fragments.shortSpaceOK
  · exact fragments.mismatchOK
  · exact fragments.badCommitOK
  · exact fragments.badIndexOK
  · exact fragments.badProofOK

#print axioms checked
end ReturnSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
