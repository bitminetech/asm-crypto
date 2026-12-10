import Proofs.BlsG1Uncompress.RISCVReplay

namespace Crypto.BlsG1Uncompress.RISCV64

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem capture_checked : checkFragment 0 capture = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem header_checked : checkFragment 0x20 [readHeader] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem compressed_checked : checkFragment 0x24 testCompressed = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem infinity_checked : checkFragment 0x2c testInfinity = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem infinity_header_checked : checkFragment 0x34 testInfinityHeader = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem tail_scan_checked : checkFragment 0x3c tailScan = true := by decide +kernel

end Crypto.BlsG1Uncompress.RISCV64
