import Proofs.BlsG1Uncompress.X86Fragments
import Proofs.BlsG1Uncompress.X86Capture
import Proofs.BlsG1Uncompress.X86StoreOne
import Proofs.BlsG1Uncompress.X86InfinityScan
import Proofs.BlsG1Uncompress.X86StatusBranch

namespace Crypto.BlsG1Uncompress.X86_64

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem capture_checked : checkFragment 0 capture = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem header_checked : checkFragment 0x17 [readHeader] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem one_checked (site : OneSite) : checkFragment site.offset site.code = true := by
  cases site <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem zero_checked : checkFragment 0xe2 zeroCode = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem header_branch_checked (test : HeaderTest) :
    checkFragment test.offset [test.check, test.branch] = true := by
  cases test <;> decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem encoding_checked : checkFragment 0x117 encodingCopy = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem clear_flags_checked : checkFragment 0x176 [clearFlags] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem status_branch_checked (site : StatusSite) :
    checkFragment site.offset [statusTest, site.branch] = true := by
  cases site <;> decide +kernel

end Crypto.BlsG1Uncompress.X86_64
