import Proofs.AES128CTR.RISCV64OperandGrants
import Proofs.BlsG2Uncompress.RISCVReplay

namespace Crypto.BlsG2Uncompress.RISCV64

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem capture_checked : checkFragment 0 capture = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem header_checked : checkFragment 0x20 [readHeader] = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem compressed_checked : checkFragment 0x24 testCompressed = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem infinity_checked : checkFragment 0x2c testInfinity = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem infinity_header_checked : checkFragment 0x34 testInfinityHeader = true := by decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem tail_scan_checked : checkFragment 0x3c tailScan = true := by decide +kernel

open Crypto.AES128CTR.RISCV64 (Op DataGrants)
open Crypto.RISCV64 (CPU Addr)

def tailBranch : Op := insn (.branch .ne 5 0 358) 4
def infinityJump : Op := insn (.jump 214) 2

set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

theorem tail_branch_checked : checkFragment 0xa8 [tailBranch] = true := by decide +kernel

theorem infinity_jump_checked : checkFragment 0x116 [infinityJump] = true := by decide +kernel

theorem tail_branch_data (s : CPU) : DataGrants [tailBranch] s := by
  apply DataGrants.no_memory
  decide +kernel

theorem infinity_jump_data (s : CPU) : DataGrants [infinityJump] s := by
  apply DataGrants.no_memory
  decide +kernel

#print axioms capture_checked
#print axioms header_checked
#print axioms compressed_checked
#print axioms infinity_checked
#print axioms infinity_header_checked
#print axioms tail_scan_checked
#print axioms tail_branch_checked
#print axioms infinity_jump_checked
#print axioms tail_branch_data
#print axioms infinity_jump_data

end Crypto.BlsG2Uncompress.RISCV64
