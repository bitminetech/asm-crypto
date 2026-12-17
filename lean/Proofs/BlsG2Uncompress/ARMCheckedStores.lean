import Proofs.BlsG2Uncompress.ARMCheckedFragments
import Proofs.BlsG2Uncompress.ARMZero
import Proofs.BlsG2Uncompress.ARMOutput

set_option maxRecDepth 36000
set_option maxHeartbeats 8500000

namespace Crypto.BlsG2Uncompress.ARM64

open Crypto.Poly1305.ARM64 (routineImage decodeAt)

theorem one_checked (site : OneSite) : Checked site.offset site.code := by cases site <;> decide +kernel

theorem zero_checked (site : ZeroSite) : Checked (zeroStart site) (zeroCode site) := by
  cases site <;> decide +kernel

theorem point_copy_checked : Checked 0x218 pointCopy := by decide +kernel

theorem infinity_jump_checked :
    decodeAt (routineImage arm64Instructions) 0x130 = some (.b 0x19c) := by decide +kernel

#print axioms one_checked
#print axioms zero_checked
#print axioms point_copy_checked
#print axioms infinity_jump_checked

end Crypto.BlsG2Uncompress.ARM64
